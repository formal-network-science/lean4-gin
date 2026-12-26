# Xu, Hu, Leskovec, Jegelka 2019 (how powerful are graph neural networks), in Lean

[![CI](https://github.com/formal-network-science/lean4-gin/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-gin/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Keyulu Xu, Weihua Hu, Jure Leskovec and Stefanie Jegelka (2019), "How Powerful are Graph
Neural Networks?", 7th International Conference on Learning Representations (ICLR 2019),
<https://arxiv.org/abs/1810.00826>. It belongs to the hub
[lean4-netsci-representation-learning](https://github.com/formal-network-science/lean4-netsci-representation-learning)
(Representation learning), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A graph neural network (GNN) computes a feature for each node of a graph by layers, each of which combines the
feature of the node with those of its neighbors, and an embedding of the graph from the features of its nodes. The
paper asks which graphs such a network can tell apart. The answer is a test from 1968, the Weisfeiler–Lehman (WL)
refinement of labels: no network does better, networks with injective functions do as well, and so does the Graph
Isomorphism Network (GIN), with sums and multi-layer perceptrons, on graphs with bounded degrees. Networks that
average, take maxima, or have perceptrons with one layer and no bias do worse.

The numbered results, and the mathematical claims of the text, the figures and the footnotes, are stated and proved,
with the one result that the proofs take from the literature. Corollary 8 is proved in a corrected form. The claims on
GIN are proved for one-hot features and graphs with bounded degrees: the paper has these conditions at single steps of
its argument, and without any bound the claims fail for rectified linear units. The experiments are not formalized.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: networks, the WL test, the subtree kernel | defined, with the claims of the text proved |
| Section 3: maximally powerful networks | proved |
| Section 4: Lemma 2, Theorem 3, Lemma 4 | proved |
| Section 4.1: Lemma 5, Corollary 6 | proved |
| Sections 4.1 and 4.2: GIN, the WL test and the subtree kernel | proved for one-hot features and graphs with bounded degrees (E3, E4) |
| Section 5.1: Lemma 7, perceptrons with one layer | proved |
| Section 5.2: mean and max-pooling, Figures 2 and 3 | proved, for graphs without isolated nodes where the paper says any graph (E5) |
| Section 5.3: Corollary 8 | proved in a corrected form: a rational factor and not an integer (E7) |
| Section 5.4: Corollary 9 | proved |
| Section 7: GIN-ε and GIN-0 | the footnote is proved; the experiments are not formalized |

## Main results

The theorems are in the Challenge, [`palomar/Gin/Challenge.lean`](palomar/Gin/Challenge.lean), with their
definitions, among them `GNN`, [`WLTest`](palomar/Gin/Challenge.lean#L124), [`ginEmbed`](palomar/Gin/Challenge.lean#L240), [`meanGNN`](palomar/Gin/Challenge.lean#L182) and [`maxGNN`](palomar/Gin/Challenge.lean#L190). The rows marked with a star are in the
library only.

| Paper | Lean | Statement |
| --- | --- | --- |
| Lemma 2 | [`Gin.lemma2`](Gin/Powerful/Upper.lean#L38) | if a GNN with `K` layers gives two graphs different embeddings, the WL test tells them apart at the iteration `K` |
| Theorem 3 | [`Gin.theorem3`](Gin/Powerful/Condition.lean#L45) | with injective functions and readout, a GNN tells apart the graphs that the WL test tells apart, with as many layers as the test needs iterations |
| Section 4 | [`GinChallenge.wl_iterations`](palomar/Gin/Challenge.lean#L279) | the test needs at most `2 B` iterations for graphs with at most `B` nodes |
| Lemma 4 | [`Gin.lemma4`](Gin/Powerful/Countability.lean#L119) | from a countable set of input features, each layer has countably many features |
| Lemma 5 | [`Gin.lemma5`](Gin/Powerful/Sum.lean#L71) | on a countable set there is `f` whose sums over multisets of bounded size are all different, so that every function of these multisets is a function of the sum |
| Corollary 6 | [`Gin.corollary6`](Gin/Powerful/Sum.lean#L125) | the same for pairs `(c, X)` and `(1 + ε) f(c) + ∑ f(x)`, for every irrational `ε` |
| Section 4.2 | [`Gin.gin_kernel`](Gin/Powerful/Network.lean#L312) | for graphs with degrees at most `B` and one-hot features, there is a GIN that tells apart exactly the graphs that the WL test does, and whose embeddings have the WL subtree kernel as inner product |
| Section 4.2 | [`Gin.gin_power`](Gin/Powerful/Network.lean#L172) | for graphs with at most `B` nodes, one hidden feature for each node is enough to tell apart exactly the graphs that the WL test does |
| Section 4.1 | [`Gin.gin_maximally_powerful`](Gin/Powerful/Network.lean#L251) | that GIN tells apart every two such graphs that any GNN with as many layers tells apart |
| Section 4.2 | [`Gin.gin_not_all_graphs`](Gin/Powerful/ReluLimits.lean#L181) | no GIN with rectified linear units has the power of the test on all graphs |
| Lemma 7 | [`Gin.lemma7`](Gin/LessPowerful/Perceptrons.lean#L51), [`Gin.perceptron_less_powerful`](Gin/LessPowerful/Perceptrons.lean#L115) | two multisets that no perceptron with one layer and no bias tells apart, and two graphs that no network with such perceptrons does, and that the WL test does |
| Section 5.2 | [`Gin.mean_max_unlabeled`](Gin/LessPowerful/Structures.lean#L98), [`Gin.mean_max_less_powerful`](Gin/LessPowerful/Structures.lean#L326) | without labels, networks that average or take maxima give all nodes one feature; they are strictly less powerful than the WL test, the graph convolutional network of Equation (2.3) included |
| Corollary 8 | [`Gin.corollary8`](Gin/LessPowerful/Mean.lean#L174), [`Gin.corollary8_integer`](Gin/LessPowerful/Mean.lean#L185) | the mean determines the distribution of a multiset; two multisets with the same distribution differ by a rational factor, which need not be an integer |
| Corollary 9 | [`Gin.corollary9`](Gin/LessPowerful/Max.lean#L38) | the maximum determines the underlying set |
| Section 7 | [`Gin.gin_zero_less_powerful`](Gin/Experiments.lean#L108) | two cycles with four nodes that some GIN tells apart and no GIN with `ε = 0` does |
| Section 3 ★ | [`Gin.maximal_iff_injective`](Gin/Powerful/Condition.lean#L71) | a network is maximally powerful if and only if its layers are injective on the pairs that occur in graphs |
| Figure 2 ★ | [`Gin.aggregators_capture`](Gin/LessPowerful/Max.lean#L75) | sums capture the multiset, means its distribution, maxima its set |

## What the audit found

| | Finding |
| --- | --- |
| E7 | in Corollary 8 the factor `k` between two multisets with the same distribution need not be an integer: `{a, a, b, b}` and `{a, a, a, b, b, b}` |
| E3 | GIN does not satisfy the conditions of Theorem 3, as the paper says it does: its sum is not injective on all multisets. A whole layer is, on what occurs in graphs with bounded degrees |
| E9 | GIN-0 is called a theoretically most powerful network, and is strictly less powerful than the WL test |
| E4 | the universal approximation theorem gives the injective functions that GIN needs only for finitely many features and sums of bounded size, by a step that is not in the paper. With rectified linear units the claims fail on infinite sets of features, and without a bound on the graphs |
| E8 | the proof of Corollary 8 uses a bound on the sizes that the statement does not have, and its function fails without one; the statement holds with another function |
| E1 | Equation (2.3) is not the rule of Kipf and Welling, unless adjacent nodes have equal degrees |
| E2 | the proof of Lemma 2 makes a function on each graph and uses it on both |
| E5 | "any unlabeled graph" needs graphs without isolated nodes |

The main results of the paper stand. The full list, with the evidence, is in [`REPORT.md`](docs/Gin/REPORT.md),
Sections 3 and 4. The proofs follow the paper's, with repairs where its argument has a gap: the report's Section 7
lists them.

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There is no
  axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean)
  checks every declaration of the library.
- Comparator accepts the Solution, with the kernel of Lean and with NanoDa.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the
  paper's argument uses.
- Agents independent of the writer checked the statements, the proofs and the report against the paper. No person
  has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [Gcn](https://github.com/formal-network-science/lean4-gcn), the formalization of Kipf and Welling (2017): the
  definition of their network, for the comparison with Equation (2.3).
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci) and
  [NetSciRepresentationLearning](https://github.com/formal-network-science/lean4-netsci-representation-learning),
  the libraries of the collection above this paper. The first provides the uniqueness of the digits of a
  number, and the multisets of the values of two functions of which one determines the other.

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Gin/`](palomar/Gin): the Challenge, the Solution, the configuration of Comparator and
the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Gin/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Gin/`](Gin) | the library: `Defs.lean`, `Preliminaries.lean` (Section 2), `Framework.lean` (Section 3), `Powerful/` (Section 4), `LessPowerful/` (Section 5), `Experiments.lean` (Section 7) |
| [`Gin/Basic/`](Gin/Basic) | general mathematics: digits and logarithms of primes, lists with equal sums of polynomials, multisets |
| [`Gin/External/`](Gin/External) | the result that the paper cites |
| [`palomar/Gin/`](palomar/Gin) | the Challenge, the Solution and the metadata |
| [`docs/Gin/`](docs/Gin) | the audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- Morris et al. (2019) proved the upper bound and a form of the lower bound at the same time. The report's Section
  10 places the paper in the literature: what is known of perceptrons as injective functions of multisets, and other
  formalizations.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6 wrote it
  in December 2026, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Gin/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
