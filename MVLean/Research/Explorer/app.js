/* ==========================================================================
   Laurent Decidability Research Observatory — Interactive Static Application
   Zero-dependency vanilla ES2020 · KaTeX CDN w/ offline fallback
   ========================================================================== */

(() => {
  'use strict';

  /* ---------- State ---------- */
  const state = {
    corpus: null,
    rankings: null,
    problemState: null,

    // Lookups
    moduleById: new Map(),
    dependentsByModule: new Map(),
    declById: new Map(),
    declByName: new Map(),
    declByModName: new Map(),
    rankByRank: new Map(),
    rankByDeclName: new Map(),

    // Active UI state
    activeTab: 'observatory',
    globalMode: 'math', // 'math' | 'plain'
    cardModes: new Map(), // rank -> 'math' | 'plain'
    expandedDeepDive: new Set(),
    expandedCode: new Set(),

    // Tab 2 filters
    lb: { lens: 'external', search: '', tier: 'ALL', vetting: 'ALL', frontier: 'ALL', wave: 'ALL', epistemic: 'ALL', sort: 'rank' },

    // Tab 3 filters & pagination
    ex: { search: '', wave: 'ALL', frontier: 'ALL', module: 'ALL', kind: 'ALL', rankedOnly: false, headlinesOnly: false, theoremsOnly: false, page: 1, pageSize: 50 },

    // Tab 4 DAG
    dag: { includeScratch: true, zoom: 1.0, selectedModuleId: null, hoveredModuleId: null },

    // Tab 5 Graveyard
    gy: { search: '', frontier: 'ALL', wave: 'ALL' },

    // Command palette
    palette: { open: false, items: [], activeIndex: 0 },
  };

  /* ---------- Utilities ---------- */
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));

  function escHtml(str) {
    return String(str ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function formatInt(n) {
    if (n === null || n === undefined || Number.isNaN(Number(n))) return '—';
    return Number(n).toLocaleString('en-US');
  }

  function formatCompactLines(n) {
    const num = Number(n || 0);
    if (num >= 1000) return `${(num / 1000).toFixed(1)}k L`;
    return `${num} L`;
  }

  function normalizeFrontier(raw) {
    const s = String(raw || '').trim().toLowerCase();
    if (!s) return 'Core';
    if (s === 'a' || s.includes('frontier a') || s.includes('r1') || s.includes('tilt') || s.includes('non-apf') || s.includes('nonapf')) return 'A';
    if (s === 'b' || s.includes('frontier b') || s.includes('perfect') || s.includes('nip') || s.includes('witt') || s.includes('bivar')) return 'B';
    if (s === 'c-pos' || s === 'c pos' || s === 'c_pos' || s.includes('c pos') || s.includes('c-pos') || s.includes('c+') || s.includes('pos') || s.includes('lu') || s.includes('unwind') || s.includes('popescu')) return 'C-Pos';
    if (s === 'c-neg' || s === 'c neg' || s === 'c_neg' || s.includes('c neg') || s.includes('c-neg') || s.includes('c-') || s.includes('neg') || s.includes('sigma3') || s.includes('defect') || s.includes('galois')) return 'C-Neg';
    if (s === 'c' || s.includes('frontier c')) return 'C-Pos';
    return 'Core';
  }

  function frontierLabel(code) {
    const norm = normalizeFrontier(code);
    switch (norm) {
      case 'A': return 'Frontier A · Tilting / R₁';
      case 'B': return 'Frontier B · Perfect L / Wₙ';
      case 'C-Pos': return 'Frontier C Pos · d≥4 LU / Unwinding';
      case 'C-Neg': return 'Frontier C Neg · Σ₃ / Wild Defect';
      default: return 'Core / Cross-Frontier';
    }
  }

  function frontierShortLabel(code) {
    const norm = normalizeFrontier(code);
    switch (norm) {
      case 'A': return 'Frontier A';
      case 'B': return 'Frontier B';
      case 'C-Pos': return 'Frontier C Pos';
      case 'C-Neg': return 'Frontier C Neg';
      default: return 'Core';
    }
  }

  function frontierColorVar(code) {
    const norm = normalizeFrontier(code);
    switch (norm) {
      case 'A': return 'var(--f-a)';
      case 'B': return 'var(--f-b)';
      case 'C-Pos': return 'var(--f-cpos)';
      case 'C-Neg': return 'var(--f-cneg)';
      default: return 'var(--f-core)';
    }
  }

  function normalizeTier(raw) {
    const s = String(raw || '').toUpperCase();
    if (s.includes('S')) return 'S';
    if (s.includes('A')) return 'A';
    return 'B';
  }

  function tierLabel(raw) {
    const t = normalizeTier(raw);
    if (t === 'S') return 'Tier S · Landmark';
    if (t === 'A') return 'Tier A · Major';
    return 'Tier B · Technical';
  }

  function epistemicClass(badge) {
    const s = String(badge || '').toLowerCase();
    if (s.includes('refut') || s.includes('counterexample') || s.includes('no-go') || s.includes('obstruction')) {
      return 'badge--epistemic-refute';
    }
    if (s.includes('param') || s.includes('paper') || s.includes('bridge') || s.includes('cond')) {
      return 'badge--epistemic-param';
    }
    return 'badge--epistemic-uncond';
  }

  const DEFAULT_LENSES = {
    external: {
      label: 'Lens A · External Mathematical Publishability',
      short_label: 'Lens A · External Publishability',
      description: 'Strictly external standalone interest, mathematical originality, sharpness, uniform forensic unconditionality, and proof depth (zero internal campaign boost).',
    },
    campaign: {
      label: 'Lens B · North-Star Campaign Leverage',
      short_label: 'Lens B · North-Star Leverage',
      description: 'Ranked by strategic leverage toward the three Laurent Decidability North Star open problems (5-axis bars show Lens A breakdown).',
    },
    formalization: {
      label: 'Lens C · Formalization / Mathlib Milestone',
      short_label: 'Lens C · Formalization Milestone',
      description: 'Lean 4 / Mathlib4 formalization engineering weight, library reusability, and generality (arbitrary-rank, all-prime, zero-discreteness) independent of classical vs. novel theorem status.',
    },
  };

  const DEFAULT_VETTING_GUIDE = {
    epistemic_note: 'Lean 4 with 0 sorry guarantees deductive validity from the stated definitions and hypotheses — not faithful cross-subfield terminology, exact citation matching on parametric hypotheses, or non-folklore novelty.',
    buckets: {
      '1': {
        id: 1,
        code: 'Bucket 1',
        label: 'Self-Contained Model-Theory Core (Ready to Lead Directly)',
        short_label: 'Ready to Lead',
        guidance: 'Definitions and hypotheses are self-contained inside the Lean formalization; ready to lead directly in external papers.',
      },
      '2': {
        id: 2,
        code: 'Bucket 2',
        label: 'Perfectoid / Tilting Collaboration (Vet with Jahnke / Kartas / Anscombe)',
        short_label: 'Vet: Perfectoid / Tilting',
        guidance: 'Strong formal core; vet exact perfectoid/tilting positioning and literature overlap with domain specialists before external submission.',
      },
      '3': {
        id: 3,
        code: 'Bucket 3',
        label: 'External AG / Ramification Framing Check (Vet with Kuhlmann / Rzepka / Temkin / Pop / Scanlon)',
        short_label: 'Vet: AG / Ramification',
        guidance: 'Deductively verified; check cross-subfield terminology, parametric hypothesis matching, and classical AG/ramification literature framing.',
      },
    },
  };

  function getLensesMeta() {
    const raw = state.rankings?.lenses || {};
    return {
      external: { ...DEFAULT_LENSES.external, ...(raw.external || {}) },
      campaign: { ...DEFAULT_LENSES.campaign, ...(raw.campaign || {}) },
      formalization: { ...DEFAULT_LENSES.formalization, ...(raw.formalization || {}) },
    };
  }

  function getVettingGuide() {
    const raw = state.rankings?.vetting_guide || {};
    const rawBuckets = raw.buckets || {};
    const mergedBuckets = {};
    for (const k of ['1', '2', '3']) {
      mergedBuckets[k] = { ...DEFAULT_VETTING_GUIDE.buckets[k], ...(rawBuckets[k] || rawBuckets[Number(k)] || {}) };
    }
    return {
      epistemic_note: raw.epistemic_note || DEFAULT_VETTING_GUIDE.epistemic_note,
      buckets: mergedBuckets,
    };
  }

  function getBucketMeta(bucketId) {
    if (bucketId === null || bucketId === undefined || bucketId === '') return null;
    const key = String(bucketId);
    const guide = getVettingGuide();
    return guide.buckets[key] || null;
  }

  function getLensRank(item, lens = state.lb.lens) {
    if (!item) return 999;
    if (lens === 'campaign') return Number(item.campaign_rank ?? item.rank ?? 999);
    if (lens === 'formalization') return Number(item.form_rank ?? item.rank ?? 999);
    return Number(item.rank ?? 999);
  }

  function getLensScore(item, lens = state.lb.lens) {
    if (!item) return 0;
    if (lens === 'campaign') return Number(item.campaign_score ?? item.score ?? 0);
    if (lens === 'formalization') return Number(item.form_score ?? item.score ?? 0);
    return Number(item.score ?? 0);
  }

  function getLensTier(item, lens = state.lb.lens) {
    if (!item) return 'B';
    if (lens === 'campaign') return normalizeTier(item.campaign_tier ?? item.tier);
    if (lens === 'formalization') return normalizeTier(item.form_tier ?? item.tier);
    return normalizeTier(item.tier);
  }

  function getWavesInfo() {
    const meta = state.corpus?.meta || {};
    const ps = state.problemState || {};
    const timeline = Array.isArray(ps.timeline) ? ps.timeline : [];

    let wavesStr = 'Waves 1–10';
    let latestWave = 10;

    if (Array.isArray(meta.waves_included) && meta.waves_included.length) {
      const nums = meta.waves_included.map(waveSortNum).filter((n) => n < 999).sort((a, b) => a - b);
      if (nums.length) {
        wavesStr = `Waves ${nums[0]}–${nums[nums.length - 1]}`;
        latestWave = nums[nums.length - 1];
      }
    } else if (typeof meta.waves_included === 'string' && meta.waves_included.trim()) {
      wavesStr = meta.waves_included.trim();
      const allNums = wavesStr.match(/\d+/g);
      if (allNums && allNums.length) latestWave = Number(allNums[allNums.length - 1]);
    } else if (timeline.length) {
      const nums = timeline.map((w) => waveSortNum(w.wave)).filter((n) => n < 999).sort((a, b) => a - b);
      if (nums.length) {
        wavesStr = `Waves ${nums[0]}–${nums[nums.length - 1]}`;
        latestWave = nums[nums.length - 1];
      }
    }

    const nextWaveLabel = ps.next_wave_label || ps.active_wave_label || `Wave ${latestWave + 1}`;
    return { wavesStr, latestWave, nextWaveLabel };
  }

  function waveLabel(w) {
    if (w === null || w === undefined || w === '') return 'Wave ?';
    const s = String(w);
    if (/^wave/i.test(s)) return s;
    if (/^\d+$/.test(s)) return `Wave ${s}`;
    return s;
  }

  function waveSortNum(w) {
    const m = String(w ?? '').match(/(\d+)/);
    return m ? Number(m[1]) : 999;
  }

  let toastTimer = null;
  function showToast(msg) {
    const el = $('#toast');
    if (!el) return;
    el.textContent = msg;
    el.hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => { el.hidden = true; }, 2200);
  }

  async function copyText(text, label = 'Copied to clipboard') {
    try {
      await navigator.clipboard.writeText(text);
      showToast(label);
    } catch {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.style.position = 'fixed';
      ta.style.opacity = '0';
      document.body.appendChild(ta);
      ta.select();
      document.execCommand('copy');
      ta.remove();
      showToast(label);
    }
  }

  /* ---------- KaTeX Math Rendering (Graceful Fallback) ---------- */
  function renderMathIn(el) {
    if (!el) return;
    if (typeof window.renderMathInElement === 'function') {
      try {
        window.renderMathInElement(el, {
          delimiters: [
            { left: '$$', right: '$$', display: true },
            { left: '\\[', right: '\\]', display: true },
            { left: '$', right: '$', display: false },
            { left: '\\(', right: '\\)', display: false },
          ],
          ignoredTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
          throwOnError: false,
          strict: false,
        });
      } catch {
        // Fallback: leave plain LaTeX readable
      }
    }
  }

  function renderLatexString(latex, displayMode = false) {
    const raw = String(latex || '').trim();
    if (!raw) return '';
    // If string contains mixed prose with $...$ or \(...\), let auto-render handle it cleanly
    const isSingleDisplayDollar = raw.startsWith('$$') && raw.endsWith('$$') && raw.indexOf('$$', 2) === raw.length - 2;
    const isSingleDisplayBracket = raw.startsWith('\\[') && raw.endsWith('\\]') && raw.indexOf('\\[', 2) === -1;
    if ((raw.includes('$') && !isSingleDisplayDollar) || raw.includes('\\(') || (raw.includes('\\[') && !isSingleDisplayBracket)) {
      return escHtml(raw);
    }
    const stripped = raw.replace(/^\$\$|\$\$$/g, '').replace(/^\\\[|\\\]$/g, '').trim();
    if (typeof window.katex === 'object' && typeof window.katex.renderToString === 'function') {
      try {
        return window.katex.renderToString(stripped, {
          displayMode,
          throwOnError: false,
          strict: false,
        });
      } catch {
        return `<span class="mono">${escHtml(raw)}</span>`;
      }
    }
    return `<span class="mono">${escHtml(raw)}</span>`;
  }

  /* ---------- Safe Inline Markdown & Mathematical Prose Formatter ---------- */
  function replaceBracedScripts(str) {
    let out = '';
    let i = 0;
    while (i < str.length) {
      const ch = str[i];
      if ((ch === '^' || ch === '_') && str[i + 1] === '{') {
        let depth = 1;
        let j = i + 2;
        while (j < str.length && depth > 0) {
          if (str[j] === '{') depth += 1;
          else if (str[j] === '}') depth -= 1;
          j += 1;
        }
        if (depth === 0) {
          const inner = applyProseMathHtml(str.slice(i + 2, j - 1));
          const tag = ch === '^' ? 'sup' : 'sub';
          out += `<${tag}>${inner}</${tag}>`;
          i = j;
          continue;
        }
      }
      out += ch;
      i += 1;
    }
    return out;
  }

  function applyProseMathHtml(escapedText) {
    let s = replaceBracedScripts(escapedText);
    // Blackboard-bold local/Laurent fields (strictly bounded, never matching snake_case)
    s = s.replace(/(?<![A-Za-z0-9_])F_p(?![A-Za-z0-9_])/g, '<span class="math-bb">𝔽</span><sub>p</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])Q_p(?![A-Za-z0-9_])/g, '<span class="math-bb">ℚ</span><sub>p</sub>');
    // Quantifier, Greek, relation & prime subscripts
    s = s.replace(/([ΣΠ∃∀ΦΘφψ≡≺⪯∂])('?)_([A-Za-z0-9α-ω∃∀]+)(?![A-Za-z0-9_])/g, '$1$2<sub>$3</sub>');
    // Named multi-character math subscripts (curated whitelist, never touching Lean snake_case)
    s = s.replace(/(?<![A-Za-z0-9_])(N?TP)_([0-9]+)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])(R)_(half)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])(M)_(crit)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])(L)_(ring|wild)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])(P)_(AS|std)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    s = s.replace(/(?<![A-Za-z0-9_])(rsw)_(log)(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    // Single-letter mathematical subscripts (strictly bounded on both sides)
    s = s.replace(/(?<![A-Za-z0-9_])([A-Za-zα-ω])_([0-9nkvKdNpπTα])(?![A-Za-z0-9_])/g, '$1<sub>$2</sub>');
    // Unbraced single-symbol superscripts (including right after </sub>, ), ], letter, or digit)
    s = s.replace(/((?:<\/sub>)|[A-Za-z0-9)\]>α-ωΑ-Ω∂𝔽ℚℤ])\^([phkdnU∞0-9])(?![A-Za-z0-9_])/g, '$1<sup>$2</sup>');
    return s;
  }

  function formatInlineDoc(rawText, { singleLine = false, mathify = false } = {}) {
    let text = String(rawText || '');
    if (!text.trim()) return '';
    if (singleLine) {
      text = text.replace(/\s+/g, ' ').trim();
    } else {
      text = text.replace(/\r\n/g, '\n').trim();
    }

    const tokens = [];
    const stash = (html) => {
      const idx = tokens.length;
      tokens.push(html);
      return `\u0000TOK${idx}\u0000`;
    };

    // 1. Protect display math $$...$$ and \[...\]
    text = text.replace(/\$\$([\s\S]+?)\$\$/g, (m) => stash(escHtml(m)));
    text = text.replace(/\\\[([\s\S]+?)\\\]/g, (m) => stash(escHtml(m)));
    // 2. Protect inline code `...`
    text = text.replace(/`([^`\n]+?)`/g, (_, code) => stash(`<code class="inline-code">${escHtml(code)}</code>`));
    // 3. Protect inline math $...$ and \(...\)
    text = text.replace(/\$(?!\s)([^$\n]+?)(?<!\s)\$/g, (m) => stash(escHtml(m)));
    text = text.replace(/\\\(([^)\n]+?)\\\)/g, (m) => stash(escHtml(m)));

    // 4. Escape remaining prose safely
    let html = escHtml(text);

    // 5. Inline **bold** formatting
    html = html.replace(/\*\*([^*\n]+?)\*\*/g, '<strong>$1</strong>');

    // 6. Optional structured math sub/sup formatting on plain prose
    if (mathify) {
      html = applyProseMathHtml(html);
    }

    // 7. Preserve paragraph/line breaks in multi-line docstrings
    if (!singleLine) {
      html = html.replace(/\n{2,}/g, '<br><br>').replace(/\n/g, '<br>');
    }

    // 8. Restore protected code & KaTeX math spans
    return html.replace(/\u0000TOK(\d+)\u0000/g, (_, idx) => tokens[Number(idx)] ?? '');
  }

  function formatMathProse(rawText) {
    return formatInlineDoc(rawText, { singleLine: true, mathify: true });
  }

  /* ---------- Lean 4 Syntax Highlighter ---------- */
  const LEAN_DECL_KW = new Set([
    'theorem', 'lemma', 'def', 'noncomputable', 'abbrev', 'structure', 'inductive', 'class',
    'instance', 'private', 'protected', 'axiom', 'example', 'opaque', 'partial',
  ]);
  const LEAN_KW = new Set([
    'by', 'have', 'haveI', 'let', 'letI', 'set', 'obtain', 'rcases', 'rintro', 'intro', 'intros',
    'refine', 'exact', 'apply', 'rw', 'rwa', 'simp', 'simpa', 'simp_all', 'simp_rw', 'dsimp',
    'unfold', 'constructor', 'induction', 'cases', 'match', 'with', 'fun', 'forall', 'exists',
    'if', 'then', 'else', 'where', 'open', 'namespace', 'section', 'end', 'import', 'variable',
    'universe', 'ring', 'ring_nf', 'linarith', 'nlinarith', 'omega', 'abel', 'field_simp',
    'calc', 'show', 'change', 'use', 'ext', 'congr', 'rfl', 'decide', 'norm_num', 'push',
    'by_cases', 'by_contra', 'subst', 'linear_combination', 'aesop', 'positivity', 'tauto',
    'classical', 'split_ifs', 'left', 'right', 'exfalso', 'revert', 'generalize', 'conv_lhs',
    'conv_rhs', 'in', 'do', 'return', 'for', 'unless', 'sorry',
  ]);
  const LEAN_TYPES = new Set([
    'Prop', 'Type', 'Sort', 'Nat', 'Int', 'Real', 'Rat', 'Bool', 'String', 'Fin', 'Finset',
    'Set', 'Multiset', 'List', 'Option', 'Subtype', 'Polynomial', 'MvPolynomial', 'PowerSeries',
    'MvPowerSeries', 'LaurentSeries', 'HahnSeries', 'ZMod', 'Valuation', 'Subgroup', 'Ideal',
    'Field', 'CommRing', 'CommSemiring', 'Ring', 'Semiring', 'Group', 'CommGroup', 'AddCommGroup',
    'Algebra', 'Module', 'RingHom', 'AlgHom', 'AlgEquiv', 'RingEquiv', 'MulEquiv', 'Equiv',
    'LinearMap', 'IntermediateField', 'Subalgebra', 'Subring', 'Localization', 'AdjoinRoot',
    'GaloisField', 'IsGalois', 'FiniteDimensional', 'CharP', 'Fact', 'PerfectRing',
    'WithZero', 'Multiplicative', 'Finsupp', 'Function',
  ]);

  const LEAN_TOKEN_RE = /(\/-[\s\S]*?-\/|--[^\n]*|"(?:\\.|[^"\\])*"|\b\d+(?:\.\d+)?\b|[∀∃→↔←↦≤≥≠¬∧∨∈∉⊆⊇∩∪×∑∏∣∤℘≃↪⧸]+|:=|\b[A-Za-z_][A-Za-z0-9_'₀₁₂₃₄₅₆₇₈₉]*\b|[ℕℤℝℚℂ𝔽]+)/g;

  function highlightLean(code) {
    const src = String(code ?? '');
    let out = '';
    let last = 0;
    LEAN_TOKEN_RE.lastIndex = 0;
    let m;
    while ((m = LEAN_TOKEN_RE.exec(src)) !== null) {
      if (m.index > last) out += escHtml(src.slice(last, m.index));
      const tok = m[0];
      if (tok.startsWith('/-') || tok.startsWith('--')) {
        out += `<span class="tok-comment">${escHtml(tok)}</span>`;
      } else if (tok.startsWith('"')) {
        out += `<span class="tok-str">${escHtml(tok)}</span>`;
      } else if (/^\d/.test(tok)) {
        out += `<span class="tok-num">${escHtml(tok)}</span>`;
      } else if (LEAN_DECL_KW.has(tok)) {
        out += `<span class="tok-decl">${escHtml(tok)}</span>`;
      } else if (LEAN_KW.has(tok)) {
        out += `<span class="tok-kw">${escHtml(tok)}</span>`;
      } else if (LEAN_TYPES.has(tok) || /^[ℕℤℝℚℂ𝔽]+$/.test(tok)) {
        out += `<span class="tok-type">${escHtml(tok)}</span>`;
      } else if (/^[∀∃→↔←↦≤≥≠¬∧∨∈∉⊆⊇∩∪×∑∏∣∤℘≃↪⧸:=-]+$/.test(tok)) {
        out += `<span class="tok-op">${escHtml(tok)}</span>`;
      } else {
        out += escHtml(tok);
      }
      last = LEAN_TOKEN_RE.lastIndex;
    }
    if (last < src.length) out += escHtml(src.slice(last));
    return out;
  }

  /* ---------- Theme Management ---------- */
  function initTheme() {
    const saved = localStorage.getItem('mvlean_explorer_theme');
    const theme = saved === 'light' ? 'light' : 'dark';
    applyTheme(theme);

    $('#theme-toggle-btn').addEventListener('click', () => {
      const current = document.documentElement.getAttribute('data-theme');
      const next = current === 'light' ? 'dark' : 'light';
      applyTheme(next);
      localStorage.setItem('mvlean_explorer_theme', next);
    });
  }

  function applyTheme(theme) {
    document.documentElement.setAttribute('data-theme', theme);
    const icon = $('#theme-toggle-icon');
    if (icon) icon.textContent = theme === 'light' ? '☾' : '☀';
  }

  /* ---------- Data Fetching & Indexing ---------- */
  async function loadAllData() {
    try {
      const [corpusRes, rankingsRes, problemRes] = await Promise.all([
        fetch('data/corpus.json', { cache: 'no-store' }),
        fetch('data/rankings.json', { cache: 'no-store' }),
        fetch('data/problem_state.json', { cache: 'no-store' }),
      ]);

      if (!corpusRes.ok || !rankingsRes.ok || !problemRes.ok) {
        throw new Error(`HTTP error loading JSON (${corpusRes.status} / ${rankingsRes.status} / ${problemRes.status})`);
      }

      const [corpus, rankingsRaw, problemState] = await Promise.all([
        corpusRes.json(),
        rankingsRes.json(),
        problemRes.json(),
      ]);

      state.corpus = corpus;
      state.rankings = Array.isArray(rankingsRaw)
        ? { ranked_theorems: rankingsRaw }
        : rankingsRaw;
      state.problemState = problemState;

      buildIndexes();
      populateFilterOptions();
      setLeaderboardLens(state.lb.lens, { render: false });
      renderHeroTelemetry();
      renderObservatory();
      renderLeaderboard();
      renderExplorer();
      renderDAG();
      renderWallsAndGraveyard();

      // Render math in hero & initially visible panel
      renderMathIn($('#hero-band'));
      renderMathIn($('#panel-observatory'));

      // Restore tab from hash if provided
      applyHashRoute();
    } catch (err) {
      const bannerWrap = $('#status-banner-wrap');
      const banner = $('#status-banner');
      bannerWrap.hidden = false;
      const isFileProto = window.location.protocol === 'file:';
      banner.innerHTML = isFileProto
        ? `<strong>Local server required to load JSON data.</strong> Browsers block <code>fetch()</code> over <code>file://</code>. Launch the Explorer cleanly with:
           <pre>cd MVLean/Research/Explorer &amp;&amp; python3 -m http.server 8765</pre>
           Then open <a href="http://localhost:8765" style="color:var(--accent)">http://localhost:8765</a>.`
        : `<strong>Could not load Explorer data files.</strong> Ensure <code>data/corpus.json</code>, <code>data/rankings.json</code>, and <code>data/problem_state.json</code> exist.<br/><small class="mono">${escHtml(err.message)}</small>`;
    }
  }

  function buildIndexes() {
    state.moduleById.clear();
    state.dependentsByModule.clear();
    state.declById.clear();
    state.declByName.clear();
    state.declByModName.clear();
    state.rankByRank.clear();
    state.rankByDeclName.clear();

    const modules = state.corpus.modules || [];
    for (const mod of modules) {
      state.moduleById.set(mod.id, mod);
      state.dependentsByModule.set(mod.id, []);
    }
    for (const mod of modules) {
      for (const imp of (mod.imports || [])) {
        if (state.dependentsByModule.has(imp)) {
          state.dependentsByModule.get(imp).push(mod.id);
        }
      }
    }

    const decls = state.corpus.declarations || [];
    for (const d of decls) {
      state.declById.set(d.id, d);
      if (!state.declByName.has(d.name)) state.declByName.set(d.name, []);
      state.declByName.get(d.name).push(d);
      state.declByModName.set(`${d.module_id}::${d.name}`, d);
    }

    const ranked = state.rankings.ranked_theorems || [];
    for (const r of ranked) {
      state.rankByRank.set(r.rank, r);
      for (const ld of (r.lean_decls || [])) {
        if (ld.name) state.rankByDeclName.set(ld.name, r);
      }
    }
  }

  function populateFilterOptions() {
    const ranked = state.rankings.ranked_theorems || [];
    const decls = state.corpus.declarations || [];
    const modules = state.corpus.modules || [];
    const retired = state.problemState.retired_branches || [];

    const fillSelect = (sel, values, formatter = (v) => v) => {
      const el = $(sel);
      if (!el) return;
      const first = el.options[0];
      el.innerHTML = '';
      el.appendChild(first);
      for (const v of values) {
        const opt = document.createElement('option');
        opt.value = v;
        opt.textContent = formatter(v);
        el.appendChild(opt);
      }
    };

    // Frontiers
    const canonicalFrontiers = ['A', 'B', 'C-Pos', 'C-Neg', 'Core'];
    const lbFrontiers = canonicalFrontiers.filter((f) => ranked.some((r) => normalizeFrontier(r.frontier) === f));
    fillSelect('#lb-frontier', lbFrontiers, frontierLabel);

    const exFrontiers = canonicalFrontiers.filter((f) => decls.some((d) => normalizeFrontier(d.frontier) === f));
    fillSelect('#ex-frontier', exFrontiers, frontierLabel);

    const gyFrontiers = canonicalFrontiers.filter((f) => retired.some((b) => normalizeFrontier(b.frontier) === f));
    fillSelect('#gy-frontier', gyFrontiers, frontierLabel);

    // Waves
    const uniqWaves = (arr) => Array.from(new Set(arr.filter((x) => x !== null && x !== undefined && x !== '').map(String)))
      .sort((a, b) => waveSortNum(a) - waveSortNum(b));

    fillSelect('#lb-wave', uniqWaves(ranked.map((r) => r.wave)), waveLabel);
    fillSelect('#ex-wave', uniqWaves(decls.map((d) => d.wave)), waveLabel);
    fillSelect('#gy-wave', uniqWaves(retired.map((b) => b.wave_killed)), waveLabel);

    // Epistemic badges
    const badges = Array.from(new Set(ranked.map((r) => r.epistemic_badge).filter(Boolean))).sort();
    fillSelect('#lb-epistemic', badges);

    // Vetting buckets
    const guide = getVettingGuide();
    fillSelect('#lb-vetting', ['1', '2', '3'], (k) => {
      const b = guide.buckets[k];
      return b ? `${b.code} · ${b.short_label}` : `Bucket ${k}`;
    });

    // Update lens switch button labels from rankings.lenses if present
    const lenses = getLensesMeta();
    const extBtn = $('#lb-lens-external');
    const campBtn = $('#lb-lens-campaign');
    const formBtn = $('#lb-lens-formalization');
    if (extBtn) extBtn.textContent = lenses.external.short_label || 'Lens A · External Publishability';
    if (campBtn) campBtn.textContent = lenses.campaign.short_label || 'Lens B · North-Star Leverage';
    if (formBtn) formBtn.textContent = lenses.formalization.short_label || 'Lens C · Formalization Milestone';

    // Modules
    const sortedMods = [...modules].sort((a, b) => {
      const wd = waveSortNum(a.wave) - waveSortNum(b.wave);
      return wd !== 0 ? wd : a.id.localeCompare(b.id);
    });
    fillSelect('#ex-module', sortedMods.map((m) => m.id), (id) => {
      const m = state.moduleById.get(id);
      return m ? `[W${waveSortNum(m.wave)}] ${m.id} (${m.decl_count})` : id;
    });
  }

  /* ---------- Hero Telemetry ---------- */
  function renderHeroTelemetry() {
    const meta = state.corpus.meta || {};
    const ranked = state.rankings.ranked_theorems || [];
    const retired = state.problemState.retired_branches || [];

    const { wavesStr } = getWavesInfo();

    $('#hero-waves-badge').textContent = `Lean 4.36.0 + Mathlib4 · ${wavesStr} Verified Corpus`;
    $('#kpi-files').textContent = formatInt(meta.total_files ?? (state.corpus.modules || []).length);
    $('#kpi-files-sub').textContent = `${formatInt(meta.prod_files ?? 0)} prod · ${formatInt(meta.scratch_files ?? 0)} scratch`;
    $('#kpi-lines').textContent = formatInt(meta.total_lines);
    $('#kpi-theorems').textContent = formatInt(meta.total_theorems_lemmas);
    $('#kpi-decls-sub').textContent = `${formatInt(meta.total_public_decls)} public decls`;

    const sorryCnt = meta.sorry_count ?? 0;
    const axCnt = meta.custom_axiom_count ?? 0;
    $('#kpi-integrity').textContent = `${sorryCnt} sorry`;
    $('#kpi-axioms-sub').textContent = axCnt === 0 ? '100% standard axioms' : `${axCnt} custom axioms`;
    $('#kpi-probes').textContent = formatInt(meta.python_probes_count);

    const sCnt = ranked.filter((r) => normalizeTier(r.tier) === 'S').length;
    const aCnt = ranked.filter((r) => normalizeTier(r.tier) === 'A').length;
    const bCnt = ranked.filter((r) => normalizeTier(r.tier) === 'B').length;
    $('#kpi-ranked').textContent = formatInt(ranked.length);
    $('#kpi-tier-sub').textContent = `${sCnt} S · ${aCnt} A · ${bCnt} B`;

    $('#nav-count-rankings').textContent = formatInt(ranked.length);
    $('#nav-count-decls').textContent = formatInt(meta.total_public_decls ?? (state.corpus.declarations || []).length);
    $('#nav-count-modules').textContent = formatInt((state.corpus.modules || []).length);
    $('#nav-count-retired').textContent = formatInt(retired.length);

    if (meta.generated_at) {
      $('#footer-generated').textContent = `Indexed ${meta.generated_at} (${wavesStr})`;
    }
  }

  /* ---------- TAB 1: Observatory ---------- */
  function renderObservatory() {
    const ps = state.problemState || {};
    const { wavesStr, nextWaveLabel } = getWavesInfo();
    const northStars = ps.north_stars || [];
    const frontiers = Array.isArray(ps.frontiers)
      ? ps.frontiers
      : Object.entries(ps.frontiers || {}).map(([k, v]) => ({ id: k, ...v }));
    const timeline = ps.timeline || [];

    const nsDesc = $('#obs-north-stars-desc');
    if (nsDesc) {
      nsDesc.textContent = `Live epistemic map of what has been proved unconditionally in Lean across ${wavesStr}, where each classical wall now stands, and the active levers for ${nextWaveLabel}.`;
    }
    const tlDesc = $('#obs-timeline-desc');
    if (tlDesc) {
      tlDesc.textContent = `Verified formalization milestones across ${wavesStr}, from foundational Artin–Schreier obstructions to the latest breakthroughs.`;
    }

    // North Stars
    $('#north-star-grid').innerHTML = northStars.map((ns) => {
      const pillars = (ns.proved_pillars || []).map((p) => `<li>${formatMathProse(p)}</li>`).join('');
      const levers = (ns.next_levers || []).map((l) => `<li>${formatMathProse(l)}</li>`).join('');
      return `
        <article class="ns-card">
          <div class="ns-card-top">
            <span class="ns-status">${formatMathProse(ns.status_label || 'Open')}</span>
            <span class="mono" style="font-size:0.72rem;color:var(--text-muted)">${escHtml(ns.id || '')}</span>
          </div>
          <h3 class="ns-title">${formatMathProse(ns.title)}</h3>
          ${ns.latex ? `<div class="ns-formula">${renderLatexString(ns.latex, true)}</div>` : ''}
          <p class="ns-summary">${formatMathProse(ns.status_summary)}</p>
          ${pillars ? `
            <div>
              <div class="ns-block-label">Lean-Verified Pillars</div>
              <ul class="pillar-list">${pillars}</ul>
            </div>` : ''}
          ${ns.exact_remaining_wall ? `
            <div class="wall-callout">
              <div class="ns-block-label">Exact Remaining Wall</div>
              <div>${formatMathProse(ns.exact_remaining_wall)}</div>
            </div>` : ''}
          ${levers ? `
            <div>
              <div class="ns-block-label">Active ${escHtml(nextWaveLabel)} Levers</div>
              <ul class="lever-list">${levers}</ul>
            </div>` : ''}
        </article>
      `;
    }).join('');

    // Frontier Cards
    const modules = state.corpus.modules || [];
    const ranked = state.rankings.ranked_theorems || [];

    $('#frontier-grid').innerHTML = frontiers.map((fr) => {
      const fKey = normalizeFrontier(fr.id || fr.code || fr.name || fr.title);
      const modCount = modules.filter((m) => normalizeFrontier(m.frontier) === fKey).length;
      const lineCount = modules.filter((m) => normalizeFrontier(m.frontier) === fKey).reduce((s, m) => s + (m.lines || 0), 0);
      const rankCount = ranked.filter((r) => normalizeFrontier(r.frontier) === fKey).length;
      const keyMods = fr.key_modules || modules.filter((m) => normalizeFrontier(m.frontier) === fKey).slice(-5).map((m) => m.id);
      const openWalls = Array.isArray(fr.open_walls)
        ? fr.open_walls
        : (fr.exact_wall || fr.open_wall ? [fr.exact_wall || fr.open_wall] : []);
      const breakthroughs = Array.isArray(fr.key_breakthroughs) ? fr.key_breakthroughs : [];
      const summary = fr.summary || fr.status_summary || fr.description || '';

      const activeWaveText = fr.wave11_active || fr.active_wave_focus || fr.next_wave_active || fr.wave10_active || '';
      const activeWaveHeading = activeWaveText.toLowerCase().startsWith(nextWaveLabel.toLowerCase())
        ? 'Active Next-Wave Focus'
        : `${nextWaveLabel} Active`;

      return `
        <article class="frontier-card frontier-card--${fKey}">
          <div class="frontier-card-head">
            <div>
              <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
                <span class="badge badge--frontier-${fKey}">${escHtml(frontierShortLabel(fKey))}</span>
                ${fr.status_label ? `<span class="badge badge--wave">${formatMathProse(fr.status_label)}</span>` : ''}
              </div>
              <h3 class="frontier-card-title">${formatMathProse(fr.title || fr.name || frontierLabel(fKey))}</h3>
              ${fr.tagline ? `<div style="font-size:0.81rem;color:var(--text-muted);margin-top:3px">${formatMathProse(fr.tagline)}</div>` : ''}
            </div>
            <div class="frontier-stats-mini">
              <span>${modCount} files</span>
              <span>${formatCompactLines(lineCount)}</span>
              <span>★ ${rankCount}</span>
            </div>
          </div>
          <p class="frontier-desc">${formatMathProse(summary)}</p>
          ${breakthroughs.length ? `
            <div>
              <div class="ns-block-label">Key Breakthroughs (${breakthroughs.length})</div>
              <ul class="pillar-list">${breakthroughs.map((b) => `<li>${formatMathProse(b)}</li>`).join('')}</ul>
            </div>` : ''}
          ${openWalls.length ? `
            <div class="wall-callout">
              <div class="ns-block-label">Exact Frontier Walls</div>
              <ul class="lever-list" style="margin-top:4px">${openWalls.map((w) => `<li style="background:transparent;border:none;padding:2px 0;color:var(--text)">• ${formatMathProse(w)}</li>`).join('')}</ul>
            </div>` : ''}
          ${activeWaveText ? `
            <div style="font-size:0.79rem;color:var(--text-secondary);padding:7px 10px;border-radius:8px;background:var(--bg-subtle);border:1px solid var(--border)">
              <strong style="color:var(--accent)">${escHtml(activeWaveHeading)}:</strong> ${formatMathProse(activeWaveText)}
            </div>` : ''}
          ${keyMods.length ? `
            <div>
              <div class="ns-block-label">Key Modules</div>
              <div class="module-pill-row">
                ${keyMods.map((mid) => `<button class="module-pill" type="button" data-jump-module="${escHtml(mid)}">${escHtml(mid)}</button>`).join('')}
              </div>
            </div>` : ''}
          <div class="frontier-card-actions">
            <button class="ghost-btn" type="button" data-jump-lb-frontier="${fKey}">View Top Ranked (${rankCount}) →</button>
            <button class="ghost-btn" type="button" data-jump-ex-frontier="${fKey}">Explore Declarations →</button>
          </div>
        </article>
      `;
    }).join('');

    // Wire Frontier card jump buttons
    $$('[data-jump-module]', $('#frontier-grid')).forEach((btn) => {
      btn.addEventListener('click', () => jumpToModuleInGraph(btn.dataset.jumpModule));
    });
    $$('[data-jump-lb-frontier]', $('#frontier-grid')).forEach((btn) => {
      btn.addEventListener('click', () => {
        state.lb.frontier = btn.dataset.jumpLbFrontier;
        $('#lb-frontier').value = state.lb.frontier;
        renderLeaderboard();
        switchTab('leaderboard');
      });
    });
    $$('[data-jump-ex-frontier]', $('#frontier-grid')).forEach((btn) => {
      btn.addEventListener('click', () => {
        state.ex.frontier = btn.dataset.jumpExFrontier;
        state.ex.page = 1;
        $('#ex-frontier').value = state.ex.frontier;
        renderExplorer();
        switchTab('explorer');
      });
    });

    // Wave Timeline SVG + Cards
    renderTimeline(timeline);
    renderMathIn($('#panel-observatory'));
  }

  function renderTimeline(timeline) {
    if (!timeline.length) return;
    const sorted = [...timeline].sort((a, b) => waveSortNum(a.wave) - waveSortNum(b.wave));
    let running = 0;
    const points = sorted.map((w) => {
      const lines = Number(w.lines || 0);
      running += lines;
      return { ...w, lines, cumulative: running };
    });

    const maxCum = Math.max(...points.map((p) => p.cumulative), 1);
    const maxWave = Math.max(...points.map((p) => p.lines), 1);
    const W = 920;
    const H = 195;
    const padL = 56;
    const padR = 26;
    const padT = 22;
    const padB = 34;
    const plotW = W - padL - padR;
    const plotH = H - padT - padB;
    const stepX = plotW / points.length;

    const bars = points.map((p, idx) => {
      const bw = Math.max(22, Math.min(54, stepX * 0.48));
      const cx = padL + stepX * (idx + 0.5);
      const bh = (p.lines / maxWave) * (plotH * 0.72);
      const y = padT + plotH - bh;
      return `
        <g class="timeline-bar" data-jump-wave="${escHtml(String(p.wave))}" style="cursor:pointer">
          <rect x="${(cx - bw / 2).toFixed(1)}" y="${y.toFixed(1)}" width="${bw.toFixed(1)}" height="${Math.max(3, bh).toFixed(1)}"
                rx="5" fill="var(--f-a)" fill-opacity="0.34" stroke="var(--f-a)" stroke-width="1.2" />
          <text x="${cx.toFixed(1)}" y="${(H - 12).toFixed(1)}" text-anchor="middle" fill="var(--text-muted)"
                font-family="var(--font-mono)" font-size="11">W${waveSortNum(p.wave)}</text>
          <text x="${cx.toFixed(1)}" y="${(y - 5).toFixed(1)}" text-anchor="middle" fill="var(--text-secondary)"
                font-family="var(--font-mono)" font-size="9.5">${formatCompactLines(p.lines)}</text>
        </g>
      `;
    }).join('');

    const polyPts = points.map((p, idx) => {
      const cx = padL + stepX * (idx + 0.5);
      const cy = padT + plotH - (p.cumulative / maxCum) * plotH;
      return `${cx.toFixed(1)},${cy.toFixed(1)}`;
    }).join(' ');

    const dots = points.map((p, idx) => {
      const cx = padL + stepX * (idx + 0.5);
      const cy = padT + plotH - (p.cumulative / maxCum) * plotH;
      return `
        <circle cx="${cx.toFixed(1)}" cy="${cy.toFixed(1)}" r="4.2" fill="var(--accent)" stroke="var(--surface)" stroke-width="1.8">
          <title>Wave ${waveSortNum(p.wave)}: ${formatInt(p.lines)} lines · Cumulative ${formatInt(p.cumulative)} lines</title>
        </circle>
      `;
    }).join('');

    const gridLines = [0, 0.5, 1].map((frac) => {
      const y = padT + plotH * (1 - frac);
      const val = Math.round((maxCum * frac) / 1000);
      return `
        <line x1="${padL}" y1="${y.toFixed(1)}" x2="${W - padR}" y2="${y.toFixed(1)}" stroke="var(--border)" stroke-dasharray="3 4" />
        <text x="${padL - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" fill="var(--text-muted)" font-family="var(--font-mono)" font-size="10">${val}k</text>
      `;
    }).join('');

    $('#timeline-chart-wrap').innerHTML = `
      <svg class="timeline-svg" viewBox="0 0 ${W} ${H}" role="img" aria-label="Corpus growth across waves">
        ${gridLines}
        ${bars}
        <polyline points="${polyPts}" fill="none" stroke="var(--accent)" stroke-width="2.4" stroke-linejoin="round" />
        ${dots}
        <text x="${W - padR}" y="14" text-anchor="end" fill="var(--accent)" font-family="var(--font-mono)" font-size="10.5">
          ● Cumulative Lines (${formatInt(running)})   ■ Per-Wave Lines
        </text>
      </svg>
    `;

    $('#timeline-list').innerHTML = points.map((p) => {
      const modCount = Array.isArray(p.modules) ? p.modules.length : Number(p.modules || 0);
      const headlines = (p.headlines || []).slice(0, 3).map((h) => `<li>${escHtml(h)}</li>`).join('');
      return `
        <button class="wave-item" type="button" data-jump-wave="${escHtml(String(p.wave))}">
          <div class="wave-item-top">
            <span class="badge badge--wave">Wave ${waveSortNum(p.wave)}</span>
            <span class="wave-item-metrics">${modCount} files · ${formatInt(p.lines)} L</span>
          </div>
          <div class="wave-item-label">${escHtml(p.label || `Wave ${p.wave}`)}</div>
          ${headlines ? `<ul class="wave-headlines">${headlines}</ul>` : ''}
        </button>
      `;
    }).join('');

    $$('[data-jump-wave]', $('.timeline-card')).forEach((el) => {
      el.addEventListener('click', () => {
        const w = el.dataset.jumpWave;
        state.ex.wave = w;
        state.ex.page = 1;
        $('#ex-wave').value = w;
        renderExplorer();
        switchTab('explorer');
      });
    });
  }

  /* ---------- TAB 2: Standalone Mathematical Importance Leaderboard ---------- */
  function setLeaderboardLens(nextLens, { render = true } = {}) {
    const lens = nextLens === 'campaign'
      ? 'campaign'
      : (nextLens === 'formalization' ? 'formalization' : 'external');
    state.lb.lens = lens;

    const extBtn = $('#lb-lens-external');
    const campBtn = $('#lb-lens-campaign');
    const formBtn = $('#lb-lens-formalization');
    if (extBtn) {
      extBtn.classList.toggle('active', lens === 'external');
      extBtn.setAttribute('aria-pressed', String(lens === 'external'));
    }
    if (campBtn) {
      campBtn.classList.toggle('active', lens === 'campaign');
      campBtn.setAttribute('aria-pressed', String(lens === 'campaign'));
    }
    if (formBtn) {
      formBtn.classList.toggle('active', lens === 'formalization');
      formBtn.setAttribute('aria-pressed', String(lens === 'formalization'));
    }

    const sortRankOpt = $('#lb-sort option[value="rank"]');
    if (sortRankOpt) {
      sortRankOpt.textContent = lens === 'campaign'
        ? 'Sort: North-Star Leverage (Lens B Rank)'
        : (lens === 'formalization'
            ? 'Sort: Formalization Milestone (Lens C Rank)'
            : 'Sort: Total Score (Lens A Rank)');
    }

    if (render) renderLeaderboard();
  }

  function renderVettingGuideBanner() {
    const el = $('#vetting-guide-banner');
    if (!el) return;
    const guide = getVettingGuide();
    const all = state.rankings?.ranked_theorems || [];
    const activeBucket = state.lb.vetting;

    const bucketOrder = ['1', '2', '3'];
    const pillsHtml = bucketOrder.map((k) => {
      const b = guide.buckets[k];
      if (!b) return '';
      const count = all.filter((r) => String(r.vetting_bucket ?? '') === k).length;
      const isActive = String(activeBucket) === k;
      return `
        <button class="bucket-pill-btn ${isActive ? `active-bucket-${k}` : ''}" type="button"
                data-select-bucket="${k}" aria-pressed="${isActive ? 'true' : 'false'}"
                title="${escHtml(b.label)} — ${escHtml(b.guidance || '')}">
          <div class="bucket-pill-head">
            <span class="badge badge--bucket-${k}">${escHtml(b.code || `Bucket ${k}`)} · ${escHtml(b.short_label || '')}</span>
            <span class="bucket-pill-count">${count}</span>
          </div>
          <div class="bucket-pill-label">${escHtml(b.label || '')}</div>
        </button>
      `;
    }).join('');

    const activeMeta = activeBucket !== 'ALL' ? guide.buckets[String(activeBucket)] : null;

    el.innerHTML = `
      <div class="vetting-guide-top">
        <div>
          <div class="vetting-guide-title">
            <span aria-hidden="true">⚖</span>
            <span>Epistemic Calibration &amp; 3-Bucket Publication / Domain-Vetting Guide</span>
          </div>
          <p class="vetting-epistemic-note">${formatInlineDoc(guide.epistemic_note, { singleLine: true })}</p>
        </div>
      </div>
      <div class="vetting-bucket-pills" role="group" aria-label="Filter by publication vetting bucket">
        ${pillsHtml}
      </div>
      ${activeMeta ? `
        <div class="vetting-active-guidance">
          <span>
            <span class="badge badge--bucket-${activeMeta.id}" style="margin-right:6px">${escHtml(activeMeta.code)}</span>
            <strong>${escHtml(activeMeta.label)}:</strong> ${formatMathProse(activeMeta.guidance || '')}
          </span>
          <button class="link-btn" type="button" id="vetting-clear-bucket-btn">Show all buckets</button>
        </div>` : ''}
    `;

    $$('[data-select-bucket]', el).forEach((btn) => {
      btn.addEventListener('click', () => {
        const next = String(state.lb.vetting) === btn.dataset.selectBucket ? 'ALL' : btn.dataset.selectBucket;
        state.lb.vetting = next;
        const sel = $('#lb-vetting');
        if (sel) sel.value = next;
        renderLeaderboard();
      });
    });

    $('#vetting-clear-bucket-btn', el)?.addEventListener('click', () => {
      state.lb.vetting = 'ALL';
      const sel = $('#lb-vetting');
      if (sel) sel.value = 'ALL';
      renderLeaderboard();
    });

    renderMathIn(el);
  }

  function getFilteredRanked() {
    const all = state.rankings?.ranked_theorems || [];
    const { lens, search, tier, vetting, frontier, wave, epistemic, sort } = state.lb;
    const q = search.trim().toLowerCase();

    const filtered = all.filter((item) => {
      if (tier !== 'ALL' && getLensTier(item, lens) !== tier) return false;
      if (vetting !== 'ALL' && String(item.vetting_bucket ?? '') !== String(vetting)) return false;
      if (frontier !== 'ALL' && normalizeFrontier(item.frontier) !== frontier) return false;
      if (wave !== 'ALL' && String(item.wave) !== String(wave)) return false;
      if (epistemic !== 'ALL' && item.epistemic_badge !== epistemic) return false;
      if (q) {
        const declNames = (item.lean_decls || []).map((d) => `${d.module_id} ${d.name}`).join(' ');
        const hay = `${item.title} ${item.short_title} ${item.plain_english} ${item.math_statement_latex} ${item.standalone_why} ${item.proof_sketch} ${item.campaign_rationale || ''} ${item.form_rationale || ''} ${item.vetting_note || ''} ${item.literature_calibration || ''} ${declNames}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });

    const sorted = [...filtered].sort((a, b) => {
      if (sort === 'rank') {
        const rd = getLensRank(a, lens) - getLensRank(b, lens);
        if (rd !== 0) return rd;
        return getLensScore(b, lens) - getLensScore(a, lens);
      }
      if (sort === 'wave_desc') {
        const wd = waveSortNum(b.wave) - waveSortNum(a.wave);
        return wd !== 0 ? wd : getLensRank(a, lens) - getLensRank(b, lens);
      }
      const sa = Number(a.scores?.[sort] ?? 0);
      const sb = Number(b.scores?.[sort] ?? 0);
      if (sb !== sa) return sb - sa;
      return getLensScore(b, lens) - getLensScore(a, lens);
    });

    return sorted;
  }

  function renderTierSummaryStrip() {
    const all = state.rankings?.ranked_theorems || [];
    const lens = state.lb.lens;
    const isCampaign = lens === 'campaign';
    const isForm = lens === 'formalization';
    const tiers = isCampaign
      ? [
          { key: 'S', label: 'Tier S', desc: 'Direct North-Star Lever (85–100)' },
          { key: 'A', label: 'Tier A', desc: 'Major Campaign Engine (72–84)' },
          { key: 'B', label: 'Tier B', desc: 'Targeted Support / Boundary (60–71)' },
        ]
      : (isForm
          ? [
              { key: 'S', label: 'Tier S', desc: 'Lean / Mathlib Landmark (85–100)' },
              { key: 'A', label: 'Tier A', desc: 'Major Formal Engine (72–84)' },
              { key: 'B', label: 'Tier B', desc: 'Targeted Formalization (60–71)' },
            ]
          : [
              { key: 'S', label: 'Tier S', desc: 'Landmark Publishable (85–100)' },
              { key: 'A', label: 'Tier A', desc: 'Major Standalone (72–84)' },
              { key: 'B', label: 'Tier B', desc: 'Sharp Technical / Classical (60–71)' },
            ]);

    $('#tier-summary-strip').innerHTML = tiers.map((t) => {
      const items = all.filter((r) => getLensTier(r, lens) === t.key);
      const activeClass = state.lb.tier === t.key ? `active-tier-${t.key}` : '';
      return `
        <button class="tier-stat-btn ${activeClass}" type="button" data-select-tier="${t.key}">
          <div class="tier-stat-top">
            <span class="badge badge--tier-${t.key}">${t.label}</span>
            <span class="tier-stat-num">${items.length}</span>
          </div>
          <div class="tier-stat-desc">${t.desc}</div>
        </button>
      `;
    }).join('');

    $$('[data-select-tier]', $('#tier-summary-strip')).forEach((btn) => {
      btn.addEventListener('click', () => {
        const next = state.lb.tier === btn.dataset.selectTier ? 'ALL' : btn.dataset.selectTier;
        state.lb.tier = next;
        $('#lb-tier').value = next;
        renderLeaderboard();
      });
    });

    // Update rubric legend context for active lens
    const lenses = getLensesMeta();
    const activeLensMeta = isCampaign ? lenses.campaign : (isForm ? lenses.formalization : lenses.external);
    const titleEl = $('#rubric-legend-title');
    const descEl = $('#rubric-legend-desc');
    if (titleEl) {
      titleEl.textContent = isCampaign
        ? `${activeLensMeta.label || 'Lens B · North-Star Leverage'} (5-Axis Lens A Breakdown Below)`
        : (isForm
            ? `${activeLensMeta.label || 'Lens C · Formalization Milestone'} (5-Axis Lens A Breakdown Below)`
            : '100-Point Reformed External Publishability Rubric (Lens A V2)');
    }
    if (descEl) {
      if (activeLensMeta.description) {
        descEl.innerHTML = formatMathProse(activeLensMeta.description);
        descEl.hidden = false;
      } else {
        descEl.hidden = true;
      }
    }
  }

  function renderLeaderboard() {
    renderVettingGuideBanner();
    renderTierSummaryStrip();
    const items = getFilteredRanked();
    const total = (state.rankings?.ranked_theorems || []).length;
    const lens = state.lb.lens;
    const isCampaign = lens === 'campaign';
    const isForm = lens === 'formalization';
    const lensTag = isCampaign
      ? 'Lens B · North-Star Leverage'
      : (isForm ? 'Lens C · Formalization Milestone' : 'Lens A · External Publishability');
    const bucketMeta = state.lb.vetting !== 'ALL' ? getBucketMeta(state.lb.vetting) : null;
    const bucketTag = bucketMeta ? ` · ${bucketMeta.code} (${bucketMeta.short_label})` : '';
    $('#lb-result-meta').textContent = `Showing ${items.length} of ${total} ranked standalone theorems · ${lensTag}${bucketTag}`;

    const container = $('#leaderboard-list');
    if (!items.length) {
      container.innerHTML = `<div class="empty-state">No ranked theorems match the current filters. <button class="link-btn" id="lb-empty-reset" type="button">Reset filters</button></div>`;
      $('#lb-empty-reset')?.addEventListener('click', resetLeaderboardFilters);
      return;
    }

    container.innerHTML = items.map((item) => {
      const activeTier = getLensTier(item, lens);
      const activeRank = getLensRank(item, lens);
      const activeScore = getLensScore(item, lens);
      const fKey = normalizeFrontier(item.frontier);
      const mode = state.cardModes.get(item.rank) || state.globalMode;
      const scores = item.scores || {};
      const isDeepOpen = state.expandedDeepDive.has(item.rank);
      const isCodeOpen = state.expandedCode.has(item.rank);
      const bucket = getBucketMeta(item.vetting_bucket);

      const hasCampaignRank = item.campaign_rank !== null && item.campaign_rank !== undefined;
      const hasFormRank = item.form_rank !== null && item.form_rank !== undefined;
      const crossLensPills = [];
      if (lens !== 'external') {
        crossLensPills.push(`<button class="badge badge--cross-lens badge--lens-external" type="button" data-switch-lens="external" data-jump-rank-id="${item.rank}" title="Switch to Lens A (External Publishability #${item.rank}, ${item.score}/100)">External #${item.rank}</button>`);
      }
      if (lens !== 'campaign' && hasCampaignRank) {
        crossLensPills.push(`<button class="badge badge--cross-lens badge--lens-campaign" type="button" data-switch-lens="campaign" data-jump-rank-id="${item.rank}" title="Switch to Lens B (North-Star Leverage #${item.campaign_rank}, ${item.campaign_score ?? '—'}/100)">Campaign #${item.campaign_rank}</button>`);
      }
      if (lens !== 'formalization' && hasFormRank) {
        crossLensPills.push(`<button class="badge badge--cross-lens badge--lens-formalization" type="button" data-switch-lens="formalization" data-jump-rank-id="${item.rank}" title="Switch to Lens C (Formalization / Mathlib Milestone #${item.form_rank}, ${item.form_score ?? '—'}/100)">Form #${item.form_rank}</button>`);
      }
      const crossLensPill = crossLensPills.join('');

      const bucketBadge = bucket
        ? `<button class="badge badge--bucket-${bucket.id}" type="button" data-card-bucket="${bucket.id}" title="${escHtml(bucket.label)}" style="cursor:pointer">${escHtml(bucket.code)} · ${escHtml(bucket.short_label)}</button>`
        : '';

      const axes = [
        { key: 'publishability', label: 'Publishability', max: 25, cls: 'pub' },
        { key: 'originality', label: 'Originality', max: 20, cls: 'ori' },
        { key: 'surprise_sharpness', label: 'Surprise', max: 20, cls: 'sur' },
        { key: 'unconditionality', label: 'Unconditionality', max: 20, cls: 'unc' },
        { key: 'proof_depth', label: 'Proof Depth', max: 15, cls: 'dep' },
      ];

      const barsHtml = axes.map((ax) => {
        const val = Number(scores[ax.key] ?? 0);
        const pct = Math.max(0, Math.min(100, (val / ax.max) * 100));
        return `
          <div class="rubric-bar-item" title="${ax.label}: ${val} / ${ax.max}">
            <div class="rubric-bar-head">
              <span>${ax.label}</span>
              <span class="rubric-bar-val">${val}/${ax.max}</span>
            </div>
            <div class="rubric-track">
              <div class="rubric-fill rubric-fill--${ax.cls}" style="width:${pct.toFixed(1)}%"></div>
            </div>
          </div>
        `;
      }).join('');

      const declChips = (item.lean_decls || []).map((ld) => {
        const loc = ld.line ? `:${ld.line}` : '';
        return `<button class="decl-link-chip" type="button" data-open-decl-mod="${escHtml(ld.module_id || '')}" data-open-decl-name="${escHtml(ld.name || '')}">${escHtml(ld.name)}<span style="opacity:0.6">${escHtml(loc)}</span></button>`;
      }).join('');

      const primaryLoc = (item.lean_decls && item.lean_decls[0])
        ? `${item.lean_decls[0].module_id}.lean:${item.lean_decls[0].line || ''}`
        : '';

      const vettingNote = String(item.vetting_note || '').trim();
      const litCal = String(item.literature_calibration || '').trim();
      const showVettingStrip = Boolean(vettingNote || litCal);
      const medalTitle = isCampaign
        ? 'Lens B · North-Star Leverage Rank'
        : (isForm ? 'Lens C · Formalization Milestone Rank' : 'Lens A · External Publishability Rank');
      const scoreLensLabel = isCampaign
        ? 'Lens B · North-Star'
        : (isForm ? 'Lens C · Formalization' : 'Lens A · External');

      return `
        <article class="rank-card rank-card--${activeTier} rank-card--lens-${lens}" id="rank-card-${item.rank}">
          <div class="rank-card-header">
            <div class="rank-medal rank-medal--${activeTier}" title="${medalTitle}">
              <span class="rank-medal-num">#${activeRank}</span>
              <span class="rank-medal-tier">${activeTier}</span>
            </div>

            <div class="rank-title-col">
              <div class="rank-badges">
                <span class="badge badge--tier-${activeTier}">${tierLabel(activeTier)}</span>
                ${crossLensPill}
                <span class="badge badge--frontier-${fKey}">${frontierShortLabel(fKey)}</span>
                <span class="badge badge--wave">${escHtml(waveLabel(item.wave))}</span>
                ${item.epistemic_badge ? `<span class="badge ${epistemicClass(item.epistemic_badge)}">${escHtml(item.epistemic_badge)}</span>` : ''}
                ${bucketBadge}
              </div>
              <h3 class="rank-title">${formatMathProse(item.title)}</h3>
            </div>

            <div class="rank-score-box">
              <div class="score-pill">
                <span class="score-pill-val">${activeScore}</span>
                <span class="score-pill-max">/100</span>
              </div>
              <span class="score-pill-lens">${scoreLensLabel}</span>
              <div class="card-mode-toggle" role="group" aria-label="Toggle statement mode">
                <button type="button" class="${mode === 'math' ? 'active' : ''}" data-card-mode="math" data-rank="${item.rank}">Math</button>
                <button type="button" class="${mode === 'plain' ? 'active' : ''}" data-card-mode="plain" data-rank="${item.rank}">Plain</button>
              </div>
            </div>
          </div>

          <div class="rubric-bars">${barsHtml}</div>

          ${isCampaign && item.campaign_rationale ? `
            <div class="campaign-rationale-box">
              <span class="callout-chip">★ North-Star Leverage</span>
              <span>${formatMathProse(item.campaign_rationale)}</span>
            </div>` : ''}

          ${isForm && item.form_rationale ? `
            <div class="form-rationale-box">
              <span class="callout-chip">◆ Formalization / Mathlib Milestone</span>
              <span>${formatMathProse(item.form_rationale)}</span>
            </div>` : ''}

          ${mode === 'math'
            ? `<div class="rank-statement-box">${renderLatexString(item.math_statement_latex || item.plain_english, true)}</div>`
            : `<div class="rank-plain-box">${formatMathProse(item.plain_english || item.math_statement_latex)}</div>`
          }

          ${showVettingStrip ? `
            <div class="vetting-meta-strip">
              ${vettingNote ? `
                <div class="vetting-meta-row">
                  ${bucket ? `<span class="badge badge--bucket-${bucket.id}">${escHtml(bucket.code)}</span>` : ''}
                  <span>${formatMathProse(vettingNote)}</span>
                </div>` : ''}
              ${litCal ? `
                <div class="lit-calibration-row">
                  <span class="lit-calibration-label">Literature Calibration</span>
                  <span>${formatMathProse(litCal)}</span>
                </div>` : ''}
            </div>` : ''}

          <div class="rank-card-footer">
            <div class="rank-decls-row">${declChips}</div>
            <div class="rank-action-btns">
              <button class="ghost-btn ${isDeepOpen ? 'active' : ''}" type="button" data-toggle-deep="${item.rank}">
                ${isDeepOpen ? '▾ Hide Analysis' : '▸ Why It Matters &amp; Proof Sketch'}
              </button>
              ${item.lean_excerpt ? `
                <button class="ghost-btn ${isCodeOpen ? 'active' : ''}" type="button" data-toggle-code="${item.rank}">
                  ${isCodeOpen ? '▾ Hide Lean 4' : '⟨/⟩ Lean 4 Code'}
                </button>` : ''}
            </div>
          </div>

          ${isDeepOpen ? `
            <div class="rank-deep-dive">
              <div class="deep-dive-col">
                <h4>Why It Matters Independently</h4>
                <p>${formatMathProse(item.standalone_why || '—')}</p>
                ${!isCampaign && item.campaign_rationale ? `
                  <p style="margin-top:8px;padding-top:8px;border-top:1px dashed var(--border)">
                    <strong style="color:var(--f-a)">North-Star Leverage (Campaign #${item.campaign_rank ?? '—'}):</strong>
                    ${formatMathProse(item.campaign_rationale)}
                  </p>` : ''}
                ${!isForm && item.form_rationale ? `
                  <p style="margin-top:8px;padding-top:8px;border-top:1px dashed var(--border)">
                    <strong style="color:var(--lens-form)">Formalization Milestone (Form #${item.form_rank ?? '—'}):</strong>
                    ${formatMathProse(item.form_rationale)}
                  </p>` : ''}
              </div>
              <div class="deep-dive-col">
                <h4>Proof Sketch</h4>
                <p>${formatMathProse(item.proof_sketch || '—')}</p>
              </div>
              <div class="deep-dive-col">
                <h4>Honest Scope &amp; Boundaries</h4>
                <p>${formatMathProse(item.honest_scope || '—')}</p>
              </div>
            </div>` : ''}

          ${isCodeOpen && item.lean_excerpt ? `
            <div class="lean-code-drawer">
              <div class="lean-code-topbar">
                <span>Lean 4.36.0 · ${escHtml(primaryLoc)}</span>
                <button class="link-btn" type="button" data-copy-excerpt="${item.rank}">Copy Lean snippet</button>
              </div>
              <pre class="lean-code-pre">${highlightLean(item.lean_excerpt)}</pre>
            </div>` : ''}
        </article>
      `;
    }).join('');

    // Wire events
    $$('[data-card-mode]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        state.cardModes.set(Number(btn.dataset.rank), btn.dataset.cardMode);
        renderLeaderboard();
      });
    });
    $$('[data-switch-lens]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        const targetRank = btn.dataset.jumpRankId;
        setLeaderboardLens(btn.dataset.switchLens);
        if (targetRank) {
          setTimeout(() => {
            $(`#rank-card-${targetRank}`)?.scrollIntoView({ behavior: 'smooth', block: 'center' });
          }, 40);
        }
      });
    });
    $$('[data-card-bucket]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        const next = String(state.lb.vetting) === btn.dataset.cardBucket ? 'ALL' : btn.dataset.cardBucket;
        state.lb.vetting = next;
        const sel = $('#lb-vetting');
        if (sel) sel.value = next;
        renderLeaderboard();
      });
    });
    $$('[data-toggle-deep]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        const rk = Number(btn.dataset.toggleDeep);
        if (state.expandedDeepDive.has(rk)) state.expandedDeepDive.delete(rk);
        else state.expandedDeepDive.add(rk);
        renderLeaderboard();
      });
    });
    $$('[data-toggle-code]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        const rk = Number(btn.dataset.toggleCode);
        if (state.expandedCode.has(rk)) state.expandedCode.delete(rk);
        else state.expandedCode.add(rk);
        renderLeaderboard();
      });
    });
    $$('[data-copy-excerpt]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        const r = state.rankByRank.get(Number(btn.dataset.copyExcerpt));
        if (r?.lean_excerpt) copyText(r.lean_excerpt, `Copied #${r.rank} Lean snippet`);
      });
    });
    $$('[data-open-decl-name]', container).forEach((btn) => {
      btn.addEventListener('click', () => {
        openDeclarationByModName(btn.dataset.openDeclMod, btn.dataset.openDeclName);
      });
    });

    renderMathIn(container);
  }

  function resetLeaderboardFilters() {
    state.lb = { lens: 'external', search: '', tier: 'ALL', vetting: 'ALL', frontier: 'ALL', wave: 'ALL', epistemic: 'ALL', sort: 'rank' };
    $('#lb-search').value = '';
    $('#lb-tier').value = 'ALL';
    const vetSel = $('#lb-vetting');
    if (vetSel) vetSel.value = 'ALL';
    $('#lb-frontier').value = 'ALL';
    $('#lb-wave').value = 'ALL';
    $('#lb-epistemic').value = 'ALL';
    $('#lb-sort').value = 'rank';
    setLeaderboardLens('external', { render: true });
  }

  /* ---------- TAB 3: Complete Theorem & Lemma Explorer ---------- */
  function getFilteredDeclarations() {
    const all = state.corpus?.declarations || [];
    const { search, wave, frontier, module, kind, rankedOnly, headlinesOnly, theoremsOnly } = state.ex;
    const q = search.trim().toLowerCase();

    return all.filter((d) => {
      if (wave !== 'ALL' && String(d.wave) !== String(wave)) return false;
      if (frontier !== 'ALL' && normalizeFrontier(d.frontier) !== frontier) return false;
      if (module !== 'ALL' && d.module_id !== module) return false;
      if (kind !== 'ALL' && d.kind !== kind) return false;
      if (rankedOnly && !d.ranking_rank && !state.rankByDeclName.has(d.name)) return false;
      if (headlinesOnly && !d.is_headline) return false;
      if (theoremsOnly && d.kind !== 'theorem' && d.kind !== 'lemma') return false;
      if (q) {
        const hay = `${d.name} ${d.full_name || ''} ${d.module_id} ${d.signature || ''} ${d.doc || ''}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
  }

  function renderExplorer() {
    const filtered = getFilteredDeclarations();
    const total = filtered.length;
    const totalPages = Math.max(1, Math.ceil(total / state.ex.pageSize));
    if (state.ex.page > totalPages) state.ex.page = totalPages;

    const start = (state.ex.page - 1) * state.ex.pageSize;
    const slice = filtered.slice(start, start + state.ex.pageSize);

    $('#ex-result-meta').textContent = total
      ? `Showing ${formatInt(start + 1)}–${formatInt(start + slice.length)} of ${formatInt(total)} declarations`
      : 'Showing 0 declarations';

    const listEl = $('#explorer-list');
    if (!slice.length) {
      listEl.innerHTML = `<div class="empty-state">No Lean declarations match these filters. <button class="link-btn" id="ex-empty-reset" type="button">Reset filters</button></div>`;
      $('#ex-empty-reset')?.addEventListener('click', resetExplorerFilters);
      $('#ex-pagination').innerHTML = '';
      return;
    }

    listEl.innerHTML = slice.map((d) => {
      const fKey = normalizeFrontier(d.frontier);
      const rk = d.ranking_rank || state.rankByDeclName.get(d.name)?.rank || null;
      const sigOneLine = String(d.signature || '').replace(/\s+/g, ' ').trim();
      return `
        <article class="decl-row" data-open-decl-id="${escHtml(d.id)}" tabindex="0" role="button">
          <div class="decl-row-top">
            <div class="decl-row-left">
              <span class="badge badge--kind badge--kind-${escHtml(d.kind)}">${escHtml(d.kind)}</span>
              <span class="decl-name">${escHtml(d.name)}</span>
              ${rk ? `<span class="badge badge--rank-gold">★ #${rk}</span>` : ''}
              ${d.is_headline && !rk ? `<span class="badge badge--wave">Headline</span>` : ''}
            </div>
            <div class="decl-row-right">
              <span class="badge badge--wave">${escHtml(d.module_id)}:${d.line}</span>
              <span class="badge badge--frontier-${fKey}">${frontierShortLabel(fKey)}</span>
              <span class="badge badge--wave">W${waveSortNum(d.wave)}</span>
            </div>
          </div>
          ${d.doc ? `<p class="decl-doc-preview">${formatInlineDoc(d.doc, { singleLine: true, mathify: true })}</p>` : ''}
          ${sigOneLine ? `<div class="decl-sig-preview">${highlightLean(sigOneLine)}</div>` : ''}
        </article>
      `;
    }).join('');

    $$('[data-open-decl-id]', listEl).forEach((row) => {
      const handler = () => {
        const d = state.declById.get(row.dataset.openDeclId);
        if (d) openDeclarationDrawer(d);
      };
      row.addEventListener('click', handler);
      row.addEventListener('keydown', (e) => {
        if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); handler(); }
      });
    });

    renderMathIn(listEl);
    renderExplorerPagination(totalPages);
  }

  function renderExplorerPagination(totalPages) {
    const pagEl = $('#ex-pagination');
    if (totalPages <= 1) { pagEl.innerHTML = ''; return; }

    const cur = state.ex.page;
    const pages = new Set([1, totalPages, cur - 1, cur, cur + 1, cur - 2, cur + 2]);
    const valid = Array.from(pages).filter((p) => p >= 1 && p <= totalPages).sort((a, b) => a - b);

    let html = `<button class="page-btn" type="button" data-page="${cur - 1}" ${cur <= 1 ? 'disabled' : ''}>← Prev</button>`;
    let prev = 0;
    for (const p of valid) {
      if (prev && p - prev > 1) html += `<span class="mono" style="color:var(--text-muted);padding:0 4px">…</span>`;
      html += `<button class="page-btn ${p === cur ? 'active' : ''}" type="button" data-page="${p}">${p}</button>`;
      prev = p;
    }
    html += `<button class="page-btn" type="button" data-page="${cur + 1}" ${cur >= totalPages ? 'disabled' : ''}>Next →</button>`;

    pagEl.innerHTML = html;
    $$('[data-page]', pagEl).forEach((btn) => {
      btn.addEventListener('click', () => {
        const p = Number(btn.dataset.page);
        if (p >= 1 && p <= totalPages) {
          state.ex.page = p;
          renderExplorer();
          $('#panel-explorer').scrollIntoView({ behavior: 'smooth', block: 'start' });
        }
      });
    });
  }

  function resetExplorerFilters() {
    state.ex = { ...state.ex, search: '', wave: 'ALL', frontier: 'ALL', module: 'ALL', kind: 'ALL', rankedOnly: false, headlinesOnly: false, theoremsOnly: false, page: 1 };
    $('#ex-search').value = '';
    $('#ex-wave').value = 'ALL';
    $('#ex-frontier').value = 'ALL';
    $('#ex-module').value = 'ALL';
    $('#ex-kind').value = 'ALL';
    $('#ex-ranked-only').checked = false;
    $('#ex-headlines-only').checked = false;
    $('#ex-theorems-only').checked = false;
    renderExplorer();
  }

  /* ---------- TAB 4: Interactive Module Dependency DAG ---------- */
  function renderDAG() {
    const allModules = state.corpus?.modules || [];
    const mods = state.dag.includeScratch
      ? allModules
      : allModules.filter((m) => !String(m.role || '').toLowerCase().includes('scratch') && !String(m.rel_path || '').includes('dreamer/'));

    // Frontier Legend
    const legFrontiers = ['Core', 'A', 'B', 'C-Pos', 'C-Neg'];
    $('#dag-frontier-legend').innerHTML = legFrontiers.map((f) => `
      <span class="badge badge--frontier-${f}">${frontierShortLabel(f)}</span>
    `).join('');

    // Group modules by wave
    const byWave = new Map();
    for (const m of mods) {
      const wn = waveSortNum(m.wave);
      if (!byWave.has(wn)) byWave.set(wn, []);
      byWave.get(wn).push(m);
    }
    const waveKeys = Array.from(byWave.keys()).sort((a, b) => a - b);
    const frontierOrder = { Core: 0, A: 1, B: 2, 'C-Pos': 3, 'C-Neg': 4 };

    const nodeW = 196;
    const nodeH = 56;
    const colGap = 54;
    const rowGap = 20;
    const padX = 24;
    const padTop = 52;
    const padBottom = 26;

    let maxRows = 1;
    const pos = new Map();

    waveKeys.forEach((wk, colIdx) => {
      const colMods = byWave.get(wk).sort((a, b) => {
        const fa = frontierOrder[normalizeFrontier(a.frontier)] ?? 9;
        const fb = frontierOrder[normalizeFrontier(b.frontier)] ?? 9;
        if (fa !== fb) return fa - fb;
        return a.id.localeCompare(b.id);
      });
      if (colMods.length > maxRows) maxRows = colMods.length;
      const x = padX + colIdx * (nodeW + colGap);
      colMods.forEach((m, rowIdx) => {
        const y = padTop + rowIdx * (nodeH + rowGap);
        pos.set(m.id, { x, y, w: nodeW, h: nodeH, mod: m });
      });
    });

    const svgW = Math.max(820, padX * 2 + waveKeys.length * nodeW + Math.max(0, waveKeys.length - 1) * colGap);
    const svgH = Math.max(540, padTop + maxRows * nodeH + Math.max(0, maxRows - 1) * rowGap + padBottom);

    // Wave column backdrops
    const colRects = waveKeys.map((wk, colIdx) => {
      const x = padX + colIdx * (nodeW + colGap) - 10;
      const colW = nodeW + 20;
      return `
        <rect class="dag-wave-col-bg" x="${x}" y="12" width="${colW}" height="${svgH - 24}" rx="12" />
        <text class="dag-wave-header" x="${x + colW / 2}" y="33" text-anchor="middle">Wave ${wk} (${byWave.get(wk).length})</text>
      `;
    }).join('');

    // Build visible edges
    const edges = [];
    for (const m of mods) {
      const target = pos.get(m.id);
      if (!target) continue;
      for (const imp of (m.imports || [])) {
        const source = pos.get(imp);
        if (!source) continue;
        edges.push({ from: imp, to: m.id, source, target });
      }
    }

    const edgeSvg = edges.map((e) => {
      const x1 = e.source.x + e.source.w;
      const y1 = e.source.y + e.source.h / 2;
      const x2 = e.target.x;
      const y2 = e.target.y + e.target.h / 2;
      let d;
      if (Math.abs(e.source.x - e.target.x) < 10) {
        // Same wave column: curved side arc
        const bend = e.source.x + e.source.w + 26;
        d = `M ${x1} ${y1} C ${bend} ${y1}, ${bend} ${y2}, ${x1} ${y2}`;
      } else {
        const dx = Math.max(36, (x2 - x1) * 0.45);
        d = `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
      }
      return `<path class="dag-edge" data-from="${escHtml(e.from)}" data-to="${escHtml(e.to)}" d="${d}" />`;
    }).join('');

    const nodeSvg = mods.map((m) => {
      const p = pos.get(m.id);
      const fKey = normalizeFrontier(m.frontier);
      const color = frontierColorVar(fKey);
      const label = m.id.length > 23 ? `${m.id.slice(0, 21)}…` : m.id;
      const meta = `${formatCompactLines(m.lines)} · ${m.theorem_count ?? m.decl_count} thms`;
      const ariaDesc = `${m.id} — ${frontierLabel(fKey)}, ${formatInt(m.lines)} lines, ${m.theorem_count ?? m.decl_count} theorems`;
      return `
        <g class="dag-node" data-mod-id="${escHtml(m.id)}" tabindex="0" role="button" aria-label="${escHtml(ariaDesc)}" transform="translate(${p.x}, ${p.y})">
          <rect class="dag-node-rect" width="${p.w}" height="${p.h}" rx="10" stroke="${color}" />
          <rect x="0" y="0" width="5" height="${p.h}" rx="2.5" fill="${color}" />
          <text class="dag-node-title" x="14" y="24">${escHtml(label)}</text>
          <text class="dag-node-meta" x="14" y="42">${escHtml(meta)}</text>
          <title>${escHtml(m.id)} — ${escHtml(frontierLabel(fKey))} · ${formatInt(m.lines)} lines · ${m.decl_count} decls</title>
        </g>
      `;
    }).join('');

    const canvas = $('#dag-canvas-inner');
    canvas.innerHTML = `
      <svg class="dag-svg" data-base-w="${svgW}" data-base-h="${svgH}" width="${svgW}" height="${svgH}" viewBox="0 0 ${svgW} ${svgH}">
        ${colRects}
        <g class="dag-edges-layer">${edgeSvg}</g>
        <g class="dag-nodes-layer">${nodeSvg}</g>
      </svg>
    `;
    applyDagZoom();

    $$('.dag-node', canvas).forEach((node) => {
      const mid = node.dataset.modId;
      const selectMod = () => {
        state.dag.selectedModuleId = mid;
        updateDagHighlights();
        renderModuleInspector(mid);
      };
      node.addEventListener('mouseenter', () => {
        state.dag.hoveredModuleId = mid;
        updateDagHighlights();
      });
      node.addEventListener('mouseleave', () => {
        state.dag.hoveredModuleId = null;
        updateDagHighlights();
      });
      node.addEventListener('focus', () => {
        state.dag.hoveredModuleId = mid;
        updateDagHighlights();
      });
      node.addEventListener('blur', () => {
        if (state.dag.hoveredModuleId === mid) {
          state.dag.hoveredModuleId = null;
          updateDagHighlights();
        }
      });
      node.addEventListener('click', selectMod);
      node.addEventListener('keydown', (e) => {
        if (e.key === 'Enter' || e.key === ' ') {
          e.preventDefault();
          selectMod();
        }
      });
    });

    if (state.dag.selectedModuleId && state.moduleById.has(state.dag.selectedModuleId)) {
      updateDagHighlights();
      renderModuleInspector(state.dag.selectedModuleId);
    }
  }

  function collectReachable(startId, adjFn) {
    const visited = new Set();
    const queue = [startId];
    while (queue.length) {
      const cur = queue.shift();
      for (const nxt of adjFn(cur)) {
        if (!visited.has(nxt)) {
          visited.add(nxt);
          queue.push(nxt);
        }
      }
    }
    return visited;
  }

  function updateDagHighlights() {
    const focusId = state.dag.hoveredModuleId || state.dag.selectedModuleId;
    const canvas = $('#dag-canvas-inner');
    if (!focusId) {
      $$('.dag-node', canvas).forEach((n) => n.classList.remove('is-dimmed', 'is-selected'));
      $$('.dag-edge', canvas).forEach((e) => e.classList.remove('is-dimmed', 'is-upstream', 'is-downstream'));
      return;
    }

    const upstream = collectReachable(focusId, (id) => state.moduleById.get(id)?.imports || []);
    const downstream = collectReachable(focusId, (id) => state.dependentsByModule.get(id) || []);

    $$('.dag-node', canvas).forEach((n) => {
      const id = n.dataset.modId;
      const keep = id === focusId || upstream.has(id) || downstream.has(id);
      n.classList.toggle('is-dimmed', !keep);
      n.classList.toggle('is-selected', id === state.dag.selectedModuleId || id === focusId);
    });

    $$('.dag-edge', canvas).forEach((e) => {
      const from = e.dataset.from;
      const to = e.dataset.to;
      const isUp = (to === focusId || upstream.has(to)) && upstream.has(from);
      const isDown = (from === focusId || downstream.has(from)) && downstream.has(to);
      e.classList.toggle('is-upstream', isUp);
      e.classList.toggle('is-downstream', isDown);
      e.classList.toggle('is-dimmed', !isUp && !isDown);
    });
  }

  function applyDagZoom() {
    const z = state.dag.zoom;
    const svg = $('.dag-svg', $('#dag-canvas-inner'));
    if (svg) {
      const bw = Number(svg.dataset.baseW || 900);
      const bh = Number(svg.dataset.baseH || 600);
      svg.setAttribute('width', String(Math.round(bw * z)));
      svg.setAttribute('height', String(Math.round(bh * z)));
    }
    $('#dag-zoom-label').textContent = `${Math.round(z * 100)}%`;
  }

  function renderModuleInspector(modId) {
    const mod = state.moduleById.get(modId);
    const panel = $('#dag-inspector');
    if (!mod) return;

    const fKey = normalizeFrontier(mod.frontier);
    const imports = (mod.imports || []).filter((id) => state.moduleById.has(id));
    const dependents = (state.dependentsByModule.get(modId) || []).filter((id) => state.moduleById.has(id));
    const topDecls = mod.top_decls || [];
    const probes = mod.probes || [];

    panel.innerHTML = `
      <div>
        <div class="rank-badges">
          <span class="badge badge--frontier-${fKey}">${frontierShortLabel(fKey)}</span>
          <span class="badge badge--wave">${escHtml(waveLabel(mod.wave))}</span>
          <span class="badge ${mod.axioms_clean !== false ? 'badge--epistemic-uncond' : 'badge--epistemic-param'}">
            ${mod.axioms_clean !== false ? '✓ Standard Axioms' : 'Check Axioms'}
          </span>
        </div>
        <h3 class="inspector-title">${escHtml(mod.id)}</h3>
        <div class="mono" style="font-size:0.74rem;color:var(--text-muted);word-break:break-all">${escHtml(mod.rel_path || mod.filename)}</div>
        ${mod.role ? `<div style="font-size:0.78rem;color:var(--accent);margin-top:4px">${escHtml(mod.role)}</div>` : ''}
      </div>

      <div class="inspector-metrics">
        <div class="inspector-metric"><strong>${formatInt(mod.lines)}</strong><span>Lines</span></div>
        <div class="inspector-metric"><strong>${formatInt(mod.theorem_count)}</strong><span>Theorems</span></div>
        <div class="inspector-metric"><strong>${formatInt(mod.decl_count)}</strong><span>Public Decls</span></div>
      </div>

      ${mod.summary ? `
        <div class="inspector-section">
          <div class="ns-block-label">Module Summary</div>
          <p style="margin:0;font-size:0.84rem;color:var(--text-secondary)">${escHtml(mod.summary)}</p>
        </div>` : ''}

      <div class="inspector-section">
        <div class="ns-block-label">Upstream Imports (${imports.length})</div>
        <div class="module-pill-row">
          ${imports.length
            ? imports.map((id) => `<button class="module-pill" type="button" data-select-mod="${escHtml(id)}">← ${escHtml(id)}</button>`).join('')
            : '<span style="font-size:0.78rem;color:var(--text-muted)">Root module (Mathlib only)</span>'}
        </div>
      </div>

      <div class="inspector-section">
        <div class="ns-block-label">Downstream Dependents (${dependents.length})</div>
        <div class="module-pill-row">
          ${dependents.length
            ? dependents.map((id) => `<button class="module-pill" type="button" data-select-mod="${escHtml(id)}">${escHtml(id)} →</button>`).join('')
            : '<span style="font-size:0.78rem;color:var(--text-muted)">Leaf module</span>'}
        </div>
      </div>

      ${topDecls.length ? `
        <div class="inspector-section">
          <div class="ns-block-label">Key Declarations</div>
          <div class="module-pill-row">
            ${topDecls.map((name) => `<button class="decl-link-chip" type="button" data-insp-decl="${escHtml(name)}">${escHtml(name)}</button>`).join('')}
          </div>
        </div>` : ''}

      ${probes.length ? `
        <div class="inspector-section">
          <div class="ns-block-label">Python Probes (${probes.length})</div>
          <ul class="lever-list">
            ${probes.map((p) => `<li class="mono" style="font-size:0.74rem">${escHtml(p.name || p.rel_path)}</li>`).join('')}
          </ul>
        </div>` : ''}

      <button class="primary-btn" type="button" id="insp-filter-explorer">
        Explore All ${formatInt(mod.decl_count)} Declarations in ${escHtml(mod.id)} →
      </button>
    `;

    $$('[data-select-mod]', panel).forEach((btn) => {
      btn.addEventListener('click', () => {
        state.dag.selectedModuleId = btn.dataset.selectMod;
        updateDagHighlights();
        renderModuleInspector(btn.dataset.selectMod);
      });
    });

    $$('[data-insp-decl]', panel).forEach((btn) => {
      btn.addEventListener('click', () => openDeclarationByModName(mod.id, btn.dataset.inspDecl));
    });

    $('#insp-filter-explorer')?.addEventListener('click', () => {
      resetExplorerFilters();
      state.ex.module = mod.id;
      $('#ex-module').value = mod.id;
      renderExplorer();
      switchTab('explorer');
    });

    renderMathIn(panel);
  }

  function jumpToModuleInGraph(modId) {
    if (!state.moduleById.has(modId)) {
      // Try case-insensitive match
      const match = Array.from(state.moduleById.keys()).find((k) => k.toLowerCase() === String(modId).toLowerCase());
      if (match) modId = match;
    }
    if (state.moduleById.has(modId)) {
      state.dag.selectedModuleId = modId;
      switchTab('graph');
      updateDagHighlights();
      renderModuleInspector(modId);
    }
  }

  /* ---------- TAB 5: Open Walls & Retired Branches Graveyard ---------- */
  function renderWallsAndGraveyard() {
    const ps = state.problemState || {};
    const { wavesStr } = getWavesInfo();
    const wallsDesc = $('#walls-section-desc');
    if (wallsDesc) {
      wallsDesc.textContent = `Every open obstruction isolated across ${wavesStr} of formalization, paired with the complete archive of settled, collapsed, or refuted approaches so no future effort repeats dead ends.`;
    }
    const frontiers = Array.isArray(ps.frontiers)
      ? ps.frontiers
      : Object.entries(ps.frontiers || {}).map(([k, v]) => ({ id: k, ...v }));

    // Open Walls Grid
    const wallCards = [];
    for (const ns of (ps.north_stars || [])) {
      if (ns.exact_remaining_wall) {
        wallCards.push({
          badge: ns.status_label || 'North Star',
          fKey: 'Core',
          title: ns.title,
          body: ns.exact_remaining_wall,
        });
      }
    }
    for (const fr of frontiers) {
      const fKey = normalizeFrontier(fr.id || fr.code || fr.name || fr.title);
      const wallsArr = Array.isArray(fr.open_walls)
        ? fr.open_walls
        : (fr.exact_wall || fr.open_wall ? [fr.exact_wall || fr.open_wall] : []);
      if (wallsArr.length) {
        wallCards.push({
          badge: frontierShortLabel(fKey),
          fKey,
          title: fr.title || fr.name || frontierLabel(fKey),
          bullets: wallsArr,
        });
      }
    }

    $('#open-walls-grid').innerHTML = wallCards.map((w) => `
      <article class="wall-card" style="border-left-color:${frontierColorVar(w.fKey)}">
        <div><span class="badge badge--frontier-${w.fKey}">${formatMathProse(w.badge)}</span></div>
        <h4>${formatMathProse(w.title)}</h4>
        ${w.bullets
          ? `<ul class="lever-list">${w.bullets.map((item) => `<li>${formatMathProse(item)}</li>`).join('')}</ul>`
          : `<p>${formatMathProse(w.body)}</p>`
        }
      </article>
    `).join('');

    renderGraveyard();
    renderMathIn($('#open-walls-grid'));
  }

  function renderGraveyard() {
    const all = state.problemState?.retired_branches || [];
    const { search, frontier, wave } = state.gy;
    const q = search.trim().toLowerCase();

    const filtered = all.filter((b) => {
      if (frontier !== 'ALL' && normalizeFrontier(b.frontier) !== frontier) return false;
      if (wave !== 'ALL' && String(b.wave_killed) !== String(wave)) return false;
      if (q) {
        const hay = `${b.title} ${b.mechanism} ${b.lean_witness} ${b.why_retired}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });

    $('#gy-result-meta').textContent = `Showing ${filtered.length} of ${all.length} retired branches`;
    const grid = $('#graveyard-grid');
    if (!filtered.length) {
      grid.innerHTML = `<div class="empty-state" style="grid-column:1/-1">No retired branches match the current filter.</div>`;
      return;
    }

    grid.innerHTML = filtered.map((b) => {
      const fKey = normalizeFrontier(b.frontier);
      const witness = String(b.lean_witness || '').trim();
      const matchedDecl = (b.lean_module && b.lean_decl && state.declByModName.get(`${b.lean_module}::${b.lean_decl}`))
        || findDeclFromWitness(witness);
      const lineSuffix = b.lean_line ? `:${b.lean_line}` : (matchedDecl?.line ? `:${matchedDecl.line}` : '');
      return `
        <article class="grave-card">
          <div class="grave-card-head">
            <span class="badge badge--frontier-${fKey}">${frontierShortLabel(fKey)}</span>
            <span class="badge badge--epistemic-refute">Retired · ${escHtml(waveLabel(b.wave_killed))}</span>
          </div>
          <h4 class="grave-title">${formatMathProse(b.title)}</h4>
          ${b.mechanism ? `<p class="grave-meta-block"><strong>Mechanism:</strong> ${formatMathProse(b.mechanism)}</p>` : ''}
          ${b.why_retired ? `<p class="grave-meta-block"><strong>Verdict:</strong> ${formatMathProse(b.why_retired)}</p>` : ''}
          ${witness ? `
            <div class="grave-witness-row">
              <span>Witness:</span>
              ${matchedDecl
                ? `<button class="decl-link-chip" type="button" data-gy-decl-id="${escHtml(matchedDecl.id)}">${escHtml(witness)}<span style="opacity:0.6">${escHtml(lineSuffix)}</span></button>`
                : `<code class="mono" style="font-size:0.75rem;color:var(--text-secondary)">${escHtml(witness)}</code>`
              }
            </div>` : ''}
        </article>
      `;
    }).join('');

    $$('[data-gy-decl-id]', grid).forEach((btn) => {
      btn.addEventListener('click', () => {
        const d = state.declById.get(btn.dataset.gyDeclId);
        if (d) openDeclarationDrawer(d);
      });
    });

    renderMathIn(grid);
  }

  function findDeclFromWitness(witnessStr) {
    if (!witnessStr) return null;
    // Try direct match or splitting Module.name / backticks
    const tokens = witnessStr.replace(/`/g, '').split(/[\s,;()]+/).filter(Boolean);
    for (const tok of tokens) {
      if (state.declByName.has(tok)) return state.declByName.get(tok)[0];
      if (tok.includes('.')) {
        const parts = tok.split('.');
        const last = parts[parts.length - 1];
        const prev = parts[parts.length - 2];
        if (state.declByModName.has(`${prev}::${last}`)) return state.declByModName.get(`${prev}::${last}`);
        if (state.declByName.has(last)) return state.declByName.get(last)[0];
      }
    }
    return null;
  }

  /* ---------- Slide-Over Declaration Detail Drawer ---------- */
  function openDeclarationByModName(modId, name) {
    let decl = state.declByModName.get(`${modId}::${name}`);
    if (!decl && state.declByName.has(name)) decl = state.declByName.get(name)[0];
    if (decl) {
      openDeclarationDrawer(decl);
    } else if (modId && state.moduleById.has(modId)) {
      jumpToModuleInGraph(modId);
    } else {
      showToast(`Declaration "${name}" not found in index`);
    }
  }

  function openDeclarationDrawer(decl) {
    const mod = state.moduleById.get(decl.module_id);
    const fKey = normalizeFrontier(decl.frontier || mod?.frontier);
    const rankedItem = (decl.ranking_rank ? state.rankByRank.get(decl.ranking_rank) : null) || state.rankByDeclName.get(decl.name);
    const bucket = rankedItem ? getBucketMeta(rankedItem.vetting_bucket) : null;
    const fileLoc = `${mod?.rel_path || `${decl.module_id}.lean`}:${decl.line}`;

    const hasCampaignRank = rankedItem && rankedItem.campaign_rank !== null && rankedItem.campaign_rank !== undefined;
    const hasFormRank = rankedItem && rankedItem.form_rank !== null && rankedItem.form_rank !== undefined;
    const vettingNote = rankedItem ? String(rankedItem.vetting_note || '').trim() : '';
    const litCal = rankedItem ? String(rankedItem.literature_calibration || '').trim() : '';

    $('#drawer-badges').innerHTML = `
      <span class="badge badge--kind badge--kind-${escHtml(decl.kind)}">${escHtml(decl.kind)}</span>
      <span class="badge badge--frontier-${fKey}">${frontierShortLabel(fKey)}</span>
      <span class="badge badge--wave">${escHtml(waveLabel(decl.wave))}</span>
      ${rankedItem ? `<span class="badge badge--rank-gold">★ External #${rankedItem.rank} (${rankedItem.score}/100)</span>` : ''}
      ${hasCampaignRank ? `<span class="badge badge--lens-campaign">Campaign #${rankedItem.campaign_rank} (${rankedItem.campaign_score ?? '—'}/100)</span>` : ''}
      ${hasFormRank ? `<span class="badge badge--lens-formalization">Form #${rankedItem.form_rank} (${rankedItem.form_score ?? '—'}/100)</span>` : ''}
      ${bucket ? `<span class="badge badge--bucket-${bucket.id}" title="${escHtml(bucket.label)}">${escHtml(bucket.code)} · ${escHtml(bucket.short_label)}</span>` : ''}
    `;

    $('#drawer-body').innerHTML = `
      <div>
        <h3 class="drawer-decl-title" id="drawer-title">${escHtml(decl.name)}</h3>
        ${decl.full_name && decl.full_name !== decl.name
          ? `<div class="mono" style="font-size:0.74rem;color:var(--text-muted);margin-top:4px;word-break:break-all">${escHtml(decl.full_name)}</div>` : ''}
      </div>

      <div class="drawer-path-row">
        <span style="word-break:break-all">${escHtml(fileLoc)}</span>
        <button class="link-btn" type="button" id="drawer-copy-path">Copy path</button>
      </div>

      ${decl.doc ? `
        <div>
          <div class="ns-block-label">Docstring</div>
          <div class="drawer-doc">${formatInlineDoc(decl.doc, { singleLine: false, mathify: true })}</div>
        </div>` : ''}

      <div>
        <div class="ns-block-label">Lean 4 Signature</div>
        <div class="lean-code-drawer" style="margin-top:0">
          <div class="lean-code-topbar">
            <span>${escHtml(decl.module_id)}.lean · line ${decl.line}</span>
            <button class="link-btn" type="button" id="drawer-copy-sig">Copy signature</button>
          </div>
          <pre class="lean-code-pre">${highlightLean(decl.signature || `${decl.kind} ${decl.name}`)}</pre>
        </div>
      </div>

      ${rankedItem ? `
        <div class="deep-dive-col">
          <h4>External #${rankedItem.rank} (${tierLabel(rankedItem.tier)}, ${rankedItem.score}/100)${hasCampaignRank ? ` · Campaign #${rankedItem.campaign_rank} (${rankedItem.campaign_score ?? '—'}/100)` : ''}${hasFormRank ? ` · Form #${rankedItem.form_rank} (${rankedItem.form_score ?? '—'}/100)` : ''} — ${formatMathProse(rankedItem.short_title || rankedItem.title)}</h4>
          <p>${formatMathProse(rankedItem.plain_english || '')}</p>
          ${rankedItem.campaign_rationale ? `
            <p style="margin-top:8px;padding-top:8px;border-top:1px dashed var(--border)">
              <strong style="color:var(--f-a)">North-Star Leverage:</strong> ${formatMathProse(rankedItem.campaign_rationale)}
            </p>` : ''}
          ${rankedItem.form_rationale ? `
            <p style="margin-top:8px;padding-top:8px;border-top:1px dashed var(--border)">
              <strong style="color:var(--lens-form)">Formalization / Mathlib Milestone:</strong> ${formatMathProse(rankedItem.form_rationale)}
            </p>` : ''}
          ${(bucket || vettingNote || litCal) ? `
            <div class="vetting-meta-strip" style="margin-top:10px">
              <div class="vetting-meta-row">
                ${bucket ? `<span class="badge badge--bucket-${bucket.id}">${escHtml(bucket.code)} · ${escHtml(bucket.short_label)}</span>` : ''}
                ${vettingNote ? `<span>${formatMathProse(vettingNote)}</span>` : ''}
              </div>
              ${litCal ? `
                <div class="lit-calibration-row">
                  <span class="lit-calibration-label">Literature Calibration</span>
                  <span>${formatMathProse(litCal)}</span>
                </div>` : ''}
            </div>` : ''}
        </div>` : ''}

      <div class="drawer-actions">
        ${mod ? `<button class="ghost-btn" type="button" id="drawer-jump-mod">⬡ Inspect ${escHtml(mod.id)} in DAG</button>` : ''}
        ${mod ? `<button class="ghost-btn" type="button" id="drawer-filter-mod">⌘ All Decls in ${escHtml(mod.id)}</button>` : ''}
        ${rankedItem ? `<button class="ghost-btn" type="button" id="drawer-jump-rank">★ Jump to Leaderboard #${rankedItem.rank}</button>` : ''}
      </div>
    `;

    $('#drawer-copy-path')?.addEventListener('click', () => copyText(fileLoc, 'Copied file:line path'));
    $('#drawer-copy-sig')?.addEventListener('click', () => copyText(decl.signature || decl.name, 'Copied Lean signature'));
    $('#drawer-jump-mod')?.addEventListener('click', () => {
      closeDrawer();
      jumpToModuleInGraph(mod.id);
    });
    $('#drawer-filter-mod')?.addEventListener('click', () => {
      closeDrawer();
      resetExplorerFilters();
      state.ex.module = mod.id;
      $('#ex-module').value = mod.id;
      renderExplorer();
      switchTab('explorer');
    });
    $('#drawer-jump-rank')?.addEventListener('click', () => {
      closeDrawer();
      resetLeaderboardFilters();
      switchTab('leaderboard');
      setTimeout(() => {
        const card = $(`#rank-card-${rankedItem.rank}`);
        card?.scrollIntoView({ behavior: 'smooth', block: 'center' });
      }, 60);
    });

    renderMathIn($('#drawer-body'));
    $('#drawer-backdrop').hidden = false;
    $('#detail-drawer').hidden = false;
  }

  function closeDrawer() {
    $('#drawer-backdrop').hidden = true;
    $('#detail-drawer').hidden = true;
    const body = $('#drawer-body');
    if (body) body.innerHTML = '';
    const badges = $('#drawer-badges');
    if (badges) badges.innerHTML = '';
  }

  /* ---------- Global Command Palette (⌘K / /) ---------- */
  function openPalette() {
    state.palette.open = true;
    $('#palette-backdrop').hidden = false;
    const input = $('#palette-input');
    input.value = '';
    input.focus();
    updatePaletteResults('');
  }

  function closePalette() {
    state.palette.open = false;
    $('#palette-backdrop').hidden = true;
  }

  function updatePaletteResults(query) {
    const q = query.trim().toLowerCase();
    const groups = [];
    const flat = [];

    const ranked = state.rankings?.ranked_theorems || [];
    const rMatches = ranked.filter((r) => {
      if (!q) return r.rank <= 6;
      return `${r.title} ${r.short_title} ${r.plain_english} ${r.campaign_rationale || ''} ${r.form_rationale || ''} ${r.vetting_note || ''} ${r.literature_calibration || ''} ${(r.lean_decls || []).map((d) => d.name).join(' ')}`.toLowerCase().includes(q);
    }).slice(0, 6);

    if (rMatches.length) {
      groups.push({ label: 'Top 40 Standalone Theorems', items: rMatches.map((r) => {
        const campTag = r.campaign_rank != null ? ` · Camp #${r.campaign_rank}` : '';
        const formTag = r.form_rank != null ? ` · Form #${r.form_rank}` : '';
        const bktTag = r.vetting_bucket != null ? ` · Bucket ${r.vetting_bucket}` : '';
        return {
          type: 'rank',
          title: `#${r.rank} · ${r.short_title || r.title}`,
          sub: `${tierLabel(r.tier)} · ${r.score}/100${campTag}${formTag}${bktTag} · ${frontierShortLabel(r.frontier)} · ${waveLabel(r.wave)}`,
          payload: r,
        };
      }) });
    }

    const mods = state.corpus?.modules || [];
    const mMatches = mods.filter((m) => {
      if (!q) return false;
      return `${m.id} ${m.summary || ''} ${m.role || ''}`.toLowerCase().includes(q);
    }).slice(0, 5);

    if (mMatches.length) {
      groups.push({ label: 'Lean Modules', items: mMatches.map((m) => ({
        type: 'module',
        title: m.id,
        sub: `${waveLabel(m.wave)} · ${frontierShortLabel(m.frontier)} · ${formatInt(m.lines)} lines · ${m.theorem_count} thms`,
        payload: m,
      })) });
    }

    const decls = state.corpus?.declarations || [];
    const dMatches = q
      ? decls.filter((d) => `${d.name} ${d.module_id} ${d.doc || ''}`.toLowerCase().includes(q)).slice(0, 12)
      : [];

    if (dMatches.length) {
      groups.push({ label: 'Lean Declarations', items: dMatches.map((d) => ({
        type: 'decl',
        title: d.name,
        sub: `${d.kind} · ${d.module_id}:${d.line} · ${waveLabel(d.wave)}`,
        payload: d,
      })) });
    }

    const retired = state.problemState?.retired_branches || [];
    const gyMatches = q
      ? retired.filter((b) => `${b.title} ${b.mechanism} ${b.lean_witness}`.toLowerCase().includes(q)).slice(0, 4)
      : [];

    if (gyMatches.length) {
      groups.push({ label: 'Retired Branches Graveyard', items: gyMatches.map((b) => ({
        type: 'retired',
        title: b.title,
        sub: `Retired ${waveLabel(b.wave_killed)} · ${frontierShortLabel(b.frontier)}`,
        payload: b,
      })) });
    }

    let idx = 0;
    let html = '';
    for (const grp of groups) {
      html += `<div class="palette-group-label">${escHtml(grp.label)}</div>`;
      for (const it of grp.items) {
        flat.push(it);
        html += `
          <button class="palette-item ${idx === 0 ? 'is-active' : ''}" type="button" data-pal-idx="${idx}">
            <span class="palette-item-main">
              <span class="palette-item-title">${escHtml(it.title)}</span>
              <span class="palette-item-sub">${escHtml(it.sub)}</span>
            </span>
            <span class="badge badge--wave">${escHtml(it.type)}</span>
          </button>
        `;
        idx++;
      }
    }

    state.palette.items = flat;
    state.palette.activeIndex = 0;

    const resEl = $('#palette-results');
    resEl.innerHTML = html || `<div class="empty-state" style="border:none">No matches for "${escHtml(query)}".</div>`;

    $$('[data-pal-idx]', resEl).forEach((btn) => {
      btn.addEventListener('click', () => executePaletteItem(Number(btn.dataset.palIdx)));
    });
  }

  function highlightPaletteActive() {
    $$('[data-pal-idx]', $('#palette-results')).forEach((el, i) => {
      const active = i === state.palette.activeIndex;
      el.classList.toggle('is-active', active);
      if (active) el.scrollIntoView({ block: 'nearest' });
    });
  }

  function executePaletteItem(i) {
    const item = state.palette.items[i];
    if (!item) return;
    closePalette();
    if (item.type === 'rank') {
      resetLeaderboardFilters();
      switchTab('leaderboard');
      setTimeout(() => {
        $(`#rank-card-${item.payload.rank}`)?.scrollIntoView({ behavior: 'smooth', block: 'center' });
      }, 60);
    } else if (item.type === 'module') {
      jumpToModuleInGraph(item.payload.id);
    } else if (item.type === 'decl') {
      openDeclarationDrawer(item.payload);
    } else if (item.type === 'retired') {
      state.gy.search = item.payload.title;
      $('#gy-search').value = item.payload.title;
      renderGraveyard();
      switchTab('walls');
    }
  }

  /* ---------- Tab Routing ---------- */
  function switchTab(tabName) {
    const valid = ['observatory', 'leaderboard', 'explorer', 'graph', 'walls'];
    if (!valid.includes(tabName)) tabName = 'observatory';
    state.activeTab = tabName;

    $$('.nav-tab').forEach((btn) => {
      const active = btn.dataset.tab === tabName;
      btn.classList.toggle('active', active);
      btn.setAttribute('aria-selected', String(active));
    });

    $$('.tab-panel').forEach((panel) => {
      const active = panel.id === `panel-${tabName}`;
      panel.hidden = !active;
      panel.classList.toggle('active', active);
    });

    if (window.location.hash !== `#${tabName}`) {
      history.replaceState(null, '', `#${tabName}`);
    }

    renderMathIn($(`#panel-${tabName}`));
  }

  function applyHashRoute() {
    const hash = window.location.hash.replace('#', '');
    if (hash) switchTab(hash);
  }

  /* ---------- Debounce Helper ---------- */
  function debounce(fn, ms = 140) {
    let t = null;
    return (...args) => {
      clearTimeout(t);
      t = setTimeout(() => fn(...args), ms);
    };
  }

  /* ---------- Event Wiring ---------- */
  function wireUI() {
    // Tabs
    $$('.nav-tab').forEach((btn) => {
      btn.addEventListener('click', () => switchTab(btn.dataset.tab));
    });
    $('#brand-home').addEventListener('click', () => switchTab('observatory'));
    window.addEventListener('hashchange', applyHashRoute);

    // Leaderboard controls
    $('#lb-lens-external')?.addEventListener('click', () => setLeaderboardLens('external'));
    $('#lb-lens-campaign')?.addEventListener('click', () => setLeaderboardLens('campaign'));
    $('#lb-lens-formalization')?.addEventListener('click', () => setLeaderboardLens('formalization'));

    $('#global-mode-math').addEventListener('click', () => {
      state.globalMode = 'math';
      state.cardModes.clear();
      $('#global-mode-math').classList.add('active');
      $('#global-mode-math').setAttribute('aria-pressed', 'true');
      $('#global-mode-plain').classList.remove('active');
      $('#global-mode-plain').setAttribute('aria-pressed', 'false');
      renderLeaderboard();
    });
    $('#global-mode-plain').addEventListener('click', () => {
      state.globalMode = 'plain';
      state.cardModes.clear();
      $('#global-mode-plain').classList.add('active');
      $('#global-mode-plain').setAttribute('aria-pressed', 'true');
      $('#global-mode-math').classList.remove('active');
      $('#global-mode-math').setAttribute('aria-pressed', 'false');
      renderLeaderboard();
    });

    $('#lb-search').addEventListener('input', debounce((e) => {
      state.lb.search = e.target.value;
      renderLeaderboard();
    }, 120));
    $('#lb-tier').addEventListener('change', (e) => { state.lb.tier = e.target.value; renderLeaderboard(); });
    $('#lb-vetting')?.addEventListener('change', (e) => { state.lb.vetting = e.target.value; renderLeaderboard(); });
    $('#lb-frontier').addEventListener('change', (e) => { state.lb.frontier = e.target.value; renderLeaderboard(); });
    $('#lb-wave').addEventListener('change', (e) => { state.lb.wave = e.target.value; renderLeaderboard(); });
    $('#lb-epistemic').addEventListener('change', (e) => { state.lb.epistemic = e.target.value; renderLeaderboard(); });
    $('#lb-sort').addEventListener('change', (e) => { state.lb.sort = e.target.value; renderLeaderboard(); });
    $('#lb-reset-btn').addEventListener('click', resetLeaderboardFilters);

    // Explorer controls
    $('#ex-search').addEventListener('input', debounce((e) => {
      state.ex.search = e.target.value;
      state.ex.page = 1;
      renderExplorer();
    }, 130));
    $('#ex-wave').addEventListener('change', (e) => { state.ex.wave = e.target.value; state.ex.page = 1; renderExplorer(); });
    $('#ex-frontier').addEventListener('change', (e) => { state.ex.frontier = e.target.value; state.ex.page = 1; renderExplorer(); });
    $('#ex-module').addEventListener('change', (e) => { state.ex.module = e.target.value; state.ex.page = 1; renderExplorer(); });
    $('#ex-kind').addEventListener('change', (e) => { state.ex.kind = e.target.value; state.ex.page = 1; renderExplorer(); });
    $('#ex-ranked-only').addEventListener('change', (e) => { state.ex.rankedOnly = e.target.checked; state.ex.page = 1; renderExplorer(); });
    $('#ex-headlines-only').addEventListener('change', (e) => { state.ex.headlinesOnly = e.target.checked; state.ex.page = 1; renderExplorer(); });
    $('#ex-theorems-only').addEventListener('change', (e) => { state.ex.theoremsOnly = e.target.checked; state.ex.page = 1; renderExplorer(); });
    $('#ex-reset-btn').addEventListener('click', resetExplorerFilters);

    // DAG controls
    $('#dag-include-scratch').addEventListener('change', (e) => {
      state.dag.includeScratch = e.target.checked;
      renderDAG();
    });
    $('#dag-zoom-in').addEventListener('click', () => {
      state.dag.zoom = Math.min(1.6, +(state.dag.zoom + 0.15).toFixed(2));
      applyDagZoom();
    });
    $('#dag-zoom-out').addEventListener('click', () => {
      state.dag.zoom = Math.max(0.55, +(state.dag.zoom - 0.15).toFixed(2));
      applyDagZoom();
    });
    $('#dag-zoom-reset').addEventListener('click', () => {
      state.dag.zoom = 1.0;
      applyDagZoom();
    });

    // Graveyard controls
    $('#gy-search').addEventListener('input', debounce((e) => { state.gy.search = e.target.value; renderGraveyard(); }, 120));
    $('#gy-frontier').addEventListener('change', (e) => { state.gy.frontier = e.target.value; renderGraveyard(); });
    $('#gy-wave').addEventListener('change', (e) => { state.gy.wave = e.target.value; renderGraveyard(); });
    $('#gy-reset-btn').addEventListener('click', () => {
      state.gy = { search: '', frontier: 'ALL', wave: 'ALL' };
      $('#gy-search').value = '';
      $('#gy-frontier').value = 'ALL';
      $('#gy-wave').value = 'ALL';
      renderGraveyard();
    });

    // Drawer close
    $('#drawer-close-btn').addEventListener('click', closeDrawer);
    $('#drawer-backdrop').addEventListener('click', closeDrawer);

    // Command palette
    $('#open-palette-btn').addEventListener('click', openPalette);
    $('#palette-backdrop').addEventListener('click', (e) => {
      if (e.target === $('#palette-backdrop')) closePalette();
    });
    $('#palette-input').addEventListener('input', (e) => updatePaletteResults(e.target.value));

    // Global keyboard shortcuts
    document.addEventListener('keydown', (e) => {
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
        e.preventDefault();
        if (state.palette.open) closePalette();
        else openPalette();
        return;
      }
      if (e.key === '/' && !state.palette.open && !['INPUT', 'TEXTAREA', 'SELECT'].includes(document.activeElement?.tagName)) {
        e.preventDefault();
        openPalette();
        return;
      }
      if (e.key === 'Escape') {
        if (state.palette.open) closePalette();
        else if (!$('#detail-drawer').hidden) closeDrawer();
        return;
      }
      if (state.palette.open) {
        if (e.key === 'ArrowDown') {
          e.preventDefault();
          if (state.palette.items.length) {
            state.palette.activeIndex = (state.palette.activeIndex + 1) % state.palette.items.length;
            highlightPaletteActive();
          }
        } else if (e.key === 'ArrowUp') {
          e.preventDefault();
          if (state.palette.items.length) {
            state.palette.activeIndex = (state.palette.activeIndex - 1 + state.palette.items.length) % state.palette.items.length;
            highlightPaletteActive();
          }
        } else if (e.key === 'Enter') {
          e.preventDefault();
          executePaletteItem(state.palette.activeIndex);
        }
      }
    });

    // Re-render KaTeX once deferred CDN scripts finish loading
    window.addEventListener('load', () => {
      if (state.corpus) {
        renderMathIn($('#hero-band'));
        renderObservatory();
        renderLeaderboard();
        renderExplorer();
        renderWallsAndGraveyard();
      }
    });
  }

  /* ---------- Bootstrap ---------- */
  document.addEventListener('DOMContentLoaded', () => {
    initTheme();
    wireUI();
    loadAllData();
  });
})();
