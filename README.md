# Adapting Families of Maps to Open Covers

**Website: <https://kim-em.github.io/families-of-maps/>**

Lemma B.0.1 of Morrison–Walker, [*The Blob Complex*](https://arxiv.org/abs/1009.5025)
(Appendix B): a complete informal proof interleaved with its Lean 4 formalization.

## Provenance

- The **Lean formalization** is [Lorenzo Luccioli](https://github.com/LorenzoLuccioli)'s
  submission to the [Lean proving benchmark](https://lean-lang.org/eval/) problem
  `families_of_maps_b01` (~5,400 lines across 22 files). It proves both the continuous
  case (clauses 1–3 of the paper's lemma) and the bi-Lipschitz variant of clause 4.
- The **informal proof** was written by Claude by reading the Lean proof (and
  deliberately *not* the paper's Appendix B); it follows the formalization's logical
  structure exactly. It is also available as a standalone document:
  [`original/informal-proof.md`](original/informal-proof.md) /
  [`original/informal-proof.pdf`](original/informal-proof.pdf).
- The **benchmark statement** was corrected on 2026-06-14: the original reading of
  "boundary subpolyhedron" made the lemma false, as Lorenzo Luccioli showed with a
  formal disproof using Harmonic's Aristotle. The corrected statement restricts
  boundary subpolyhedra to genuine faces of the polyhedron.

## Layout

- `FamiliesOfMaps/` — the literate [Verso](https://github.com/leanprover/verso)
  sources: prose interleaved with the Lean code. Every ```lean block is elaborated
  and type-checked against Mathlib when the site is built.
- `original/` — the verbatim benchmark submission: `ChallengeDeps.lean` (trusted
  definitions), `Challenge.lean` (the problem statement, with `sorry`s),
  `Submission.lean` + `Submission/` (the proof), `Solution.lean` (root-namespace
  theorems delegating to the proof), and `WorkspaceTest.lean` (benchmark harness).
  The site renders `ChallengeDeps` and the `Submission` tree — the proof itself;
  `Challenge`/`Solution`/`WorkspaceTest` are benchmark plumbing and live only here.
- `scripts/check_coverage.py` — CI check that every line of the original proof
  (modulo `import` lines and module docstrings) appears verbatim in the literate
  sources, in order.

## Building

```
lake exe cache get
lake build
lake exe families-of-maps
```

The site is generated into `_out/html-multi`.

## License

Apache 2.0. The Lean proof is © its author, Lorenzo Luccioli, released under
Apache 2.0 as part of the Lean proving benchmark.

🤖 Site prepared with Claude Code.

## Regenerating chapters

The literate chapters were assembled from the compact specs in `specs/` by the
`assemble.py` / `convert_md.py` helpers of the `verso-parallel-text` skill
(see <https://github.com/kim-em/.claude>, `skills/verso-parallel-text/`):

```
convert_md.py original/informal-proof.md /tmp/converted.md
assemble.py specs/<Chapter>.spec FamiliesOfMaps/<Chapter>.lean --repo . --md /tmp/converted.md
```
