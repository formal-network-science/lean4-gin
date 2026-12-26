# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code in the VS Code extension, version 2.1.358, in one session, with the model Claude Opus
  5.6 (`claude-opus-5-6`) for the main session and for the sub-agents that searched the literature and checked the
  work. A sub-agent with the model Claude Haiku 5.5 (`claude-haiku-5-5`) fetched web pages.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.3.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6) checked the
  statements, the proofs and the report against the LaTeX source of the paper.

## First formalization (2026-12-26)

How it was made:

- The main session read the LaTeX source, wrote the inventory of the claims, the definitions, the statements and
  the Challenge, and proved them.
- A first sub-agent searched the literature for earlier formalizations, later versions of the paper and the works
  that the report cites.
- A second sub-agent checked the statements against the paper, and a third compared the proofs with the paper's.
  Neither found a false theorem. They asked for a statement of the paper's claim on GCN in the Challenge, for GIN
  to be measured against the conditions of Theorem 3, for claims that had no statement, for departures to be
  declared, and for corrections of docstrings. The main session made them.
- A fourth sub-agent checked the statements that had changed. It found no false or vacuous statement, and it
  observed that a bound on the degrees suffices for the results on GIN. The main session generalized them and
  corrected docstrings, a quotation and the routes.
- A fifth sub-agent checked the report, the README and the metadata against the paper, the Lean code and the cited
  works. It found that approximation is enough for GIN on finite sets, where the report asked for interpolation, that
  the results on GIN hold for one-hot features and not for all features with finitely many values, and that the report
  left out theorems of Geerts, Mazowiecki and Pérez on the weight of the node's own feature. The main session
  verified these points against the sources and corrected the documents.
- A sub-agent fetched web pages.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the documents.

Figures, from the start, 2026-12-26 08:43 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-26 09:54 (UTC−08:00), from the session transcript:

- elapsed time: 1.18 h;
- sub-agents: 6, at most 2 running at once, 0.6 h of work in all;
- sub-agents: 220 tool calls; tokens: 0.20M output, 1.44M input, 10M cache reads;
- main session: 211 tool calls; tokens: 0.46M output, 1.50M input, 29M cache reads;
- model calls: `claude-opus-5-6`, 138 by the main session and 64 by the sub-agents; `claude-haiku-5-5`, 2 by the
  sub-agents.
