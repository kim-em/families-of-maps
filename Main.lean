import VersoManual
import FamiliesOfMaps

open Verso.Genre Manual

def customCss : String := "
/* === Families of Maps: Custom Theme === */
/* Slate blue and amber accents over the default Verso theme */

:root {
  /* Headings */
  --verso-structure-color: #33506d;

  /* TOC sidebar */
  --verso-toc-background-color: #f0f4f8;

  /* Selection highlight */
  --verso-selected-color: #fdeecd;

  /* Code syntax highlighting */
  --verso-code-keyword-color: #33506d;
  --verso-code-const-color: #5a4a3a;
}

/* ===== Header bar ===== */
header {
  background: linear-gradient(135deg, #33506d 0%, #41618a 100%) !important;
  box-shadow: 0 2px 8px rgba(51, 80, 109, 0.3) !important;
}
.header-title, .header-title h1 {
  color: white !important;
}

/* ===== Section headings ===== */
h1, h2, h3 {
  color: #33506d;
}

/* ===== Links ===== */
a {
  color: #446a9c;
}
a:hover {
  color: #c77d2b;
}

/* ===== TOC sidebar ===== */
#toc .split-toc .title a {
  color: #33506d;
}
#toc .split-toc .title .current a {
  color: #c77d2b;
  font-weight: bold;
}

/* ===== Prev/next navigation ===== */
.prev-next-buttons a {
  color: #c77d2b !important;
  font-weight: 600;
}
.prev-next-buttons a:hover {
  color: #a86315 !important;
}
.prev-next-buttons .arrow {
  color: #c77d2b;
}

/* ===== Definition / Theorem / Lemma boxes ===== */

/* Definitions: slate accent */
section:has(> h2[id*='Definition']) {
  background: #f4f7fa;
  border-left: 4px solid #33506d;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Definition']) > h2 {
  margin-top: 0.3rem;
}

/* Theorems: amber accent */
section:has(> h2[id*='Theorem']) {
  background: #fdf7ee;
  border-left: 4px solid #c77d2b;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Theorem']) > h2 {
  margin-top: 0.3rem;
  color: #a86315;
}

/* Propositions and Lemmas: muted blue accent */
section:has(> h2[id*='Proposition']),
section:has(> h2[id*='Lemma']),
section:has(> h2[id*='Corollary']) {
  background: #f5f8f9;
  border-left: 4px solid #7a9cb8;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Proposition']) > h2,
section:has(> h2[id*='Lemma']) > h2,
section:has(> h2[id*='Corollary']) > h2 {
  margin-top: 0.3rem;
}

/* Remarks and Cases: subtle grey */
section:has(> h2[id*='Remark']),
section:has(> h2[id*='Case']) {
  background: #f8f8f8;
  border-left: 4px solid #b0b0b0;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Remark']) > h2,
section:has(> h2[id*='Case']) > h2 {
  margin-top: 0.3rem;
  color: #666;
}

/* ===== Lean code blocks: more separation from prose ===== */
code.hl.lean.block {
  background: #f7f5ef !important;
  border-left: 3px solid #446a9c;
  padding: 0.75rem 1rem !important;
  border-radius: 4px;
  display: block;
  margin: 1.5rem 0;
  box-shadow: 0 1px 3px rgba(0,0,0,0.06);
  font-size: 0.88em;
  overflow-x: auto;
}

/* Doc comments in code blocks */
.doc-comment.token {
  color: #446a9c !important;
}

/* ===== Display math breathing room ===== */
code.math.display {
  display: block;
  margin: 1.2rem 0;
}

/* ===== QED symbol: right-aligned ===== */
.qed-square {
  float: right;
  margin-left: 1em;
}

/* ===== Inline code ===== */
code.math.inline, code.math.display {
  color: #3a3a3a;
}

/* ===== Permalink widget ===== */
.permalink-widget a {
  color: #b9c8d8 !important;
}
.permalink-widget a:hover {
  color: #c77d2b !important;
}

/* ===== Search box ===== */
input[type='search'] {
  border-color: #b9c8d8 !important;
}
input[type='search']:focus {
  border-color: #446a9c !important;
  outline-color: #446a9c;
}

/* ===== Home page title section ===== */
.titlepage {
  text-align: center;
  padding: 2rem 0 1.5rem;
  margin-bottom: 1.5rem;
  border-bottom: 2px solid #e5ebf1;
}
.titlepage h1 {
  font-size: 2.2rem;
  letter-spacing: -0.02em;
  margin-bottom: 0.3rem;
}
.titlepage .authors {
  font-size: 1.15rem;
  color: #666;
  margin-bottom: 1.2rem;
}
.titlepage + p,
.titlepage ~ p {
  max-width: 38rem;
  margin-left: auto;
  margin-right: auto;
  text-align: center;
  color: #444;
  line-height: 1.6;
}

/* Home page Contents heading */
.titlepage ~ section > h2 {
  text-align: center;
  margin-top: 2rem;
}
.titlepage ~ section .section-toc {
  list-style: none;
  padding: 0;
  text-align: center;
}
.titlepage ~ section .section-toc li {
  padding: 0.4rem 0;
}
.titlepage ~ section .section-toc a {
  font-size: 1.1rem;
  font-weight: 500;
}
"

def customJs : String := "
// Right-align QED squares
document.addEventListener('DOMContentLoaded', () => {
  function markQedSquares() {
    document.querySelectorAll('.math.inline').forEach(el => {
      var t = el.textContent.replace(/\\s/g, '');
      if (/^(\\\\blacksquare|\\\\square|□|■)+$/.test(t)) {
        el.classList.add('qed-square');
      }
    });
  }
  markQedSquares();
  // Re-check after KaTeX renders
  setTimeout(markQedSquares, 500);
});
"

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2
  extraCss := [customCss]
  extraJs := [customJs]

def main := manualMain (%doc FamiliesOfMaps) (config := config)
