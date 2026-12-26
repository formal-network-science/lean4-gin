# Audit of the paper and the formalization

Paper: K. Xu, W. Hu, J. Leskovec, S. Jegelka, *How Powerful are Graph Neural Networks?*, 7th International
Conference on Learning Representations (ICLR 2019), <https://arxiv.org/abs/1810.00826>. The audit was made
against the LaTeX source of [version 3](https://arxiv.org/abs/1810.00826v3), the latest on arXiv. Section, result
and equation numbers are the paper's. The claims of its running text have labels of their own, listed in
[`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- The numbered results of the paper and the mathematical claims of its text, figures and footnotes are stated and
  proved. One numbered statement had to change: Corollary 8 says that a factor is an integer, and it is a rational
  number (E7). The claims on the Graph Isomorphism Network are proved for one-hot encodings of finitely many
  values, and for graphs with bounded degrees. The paper has these conditions at single steps, and does not repeat
  them for the claims (E4).
- The one result that the proofs take from the literature, exact interpolation by a network with one hidden layer
  (Hornik, Stinchcombe and White 1989), is proved in [`Gin/External/`](../../Gin/External) by the source's argument
  (Section 2).
- `lake build` succeeds, with `sorry` only in the Challenge, whose theorems the Solution proves. No declaration
  uses an axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks this for every declaration of the library.
- Comparator accepts the Solution of [`palomar/Gin/`](../../palomar/Gin).
- The proofs follow the paper's, with the repairs of Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | E3: the Graph Isomorphism Network does not satisfy the conditions of Theorem 3, since its sum is not injective on all multisets. E7: in Corollary 8, two multisets with the same distribution need not be `(S, m)` and `(S, k · m)` for an integer `k`. E9: GIN-0 is not a most powerful network |
| Gaps in proofs | E2: the proof of Lemma 2 makes a function on each graph and uses it on both. E4: universal approximation gives the injective functions that GIN needs only for finitely many features and sums of bounded size, and by a step that is not in the paper. E8: the proof of Corollary 8 uses a bound on the sizes that the statement does not have, and gives no argument for its function |
| Descriptions of other work | E1: Equation (2.3) is not the propagation rule of Kipf and Welling, except when adjacent nodes have equal degrees |
| Missing hypotheses | the generalization of the Weisfeiler–Lehman test by GIN needs a bound on the graphs (E4), "any unlabeled graph" needs graphs without isolated nodes (E5), and others are in Section 4 |
| Slips | E6: the reason given for the sum in Figure 3b is a computation of means. E10: details of the proofs |
| Redundant hypotheses | Lemma 2 does not need the graphs to be non-isomorphic (Section 5) |
| Use of cited results | the universal approximation theorem is applied to functions on countable sets, beyond what it says (E4) |

The main results of the paper stand: a graph neural network (GNN) is at most as powerful as the
Weisfeiler–Lehman (WL) test, injective functions make it as powerful, and the Graph Isomorphism Network (GIN)
reaches this power, on graphs with bounded degrees and one-hot features. Networks that aggregate by
means or by maxima, and networks with perceptrons with one layer and no bias, are strictly less powerful.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| A network with one hidden layer takes any values at finitely many points | Sections 4.1 and 5.1, the functions `f` and `φ` as multi-layer perceptrons | Hornik, Stinchcombe, White 1989, Theorem 2.5 | [`External.Hornik1989.theorem2_5`](../../Gin/External/Hornik1989/Interpolation.lean#L108) | the source's: increasing points on a line, then a vector that separates the points |

The paper cites the universal approximation theorem of this work and of Hornik (1991), which gives functions close to
`f` and `φ` (E4). Theorem 2.5 is in the same work and gives their exact values on finite sets. It is about activation
functions that increase from `0` to `1`. The rectified linear unit (ReLU) is not one, and the difference of two of them is.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| `ℕ × ℕ` is countable by `(m, n) ↦ 2^(m-1) (2n - 1)`, and so are the finite powers of a countable set | the proof of Lemma 4 | [`Gin.pairing_bijective`](../../Gin/Powerful/Countability.lean#L27), [`Gin.countable_pow`](../../Gin/Powerful/Countability.lean#L54) |
| The digits of a number in a base are unique | the proof of Lemma 5, "`N`-digit presentation" | [`Nat.eq_of_sum_mul_pow_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Data/Nat/DigitsUnique.lean#L15), and [`Finsupp.eq_of_sum_mul_inv_pow_eq`](../../Gin/Basic/NumberTheory/DigitSums.lean#L27) in [`Gin/Basic/`](../../Gin/Basic) |
| A nonzero rational multiple of an irrational number is irrational | the proof of Corollary 6 | `Irrational.mul_ratCast` in Mathlib |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Hornik et al. 1989, Hornik 1991: universal approximation | Sections 4.1 and 5.1 | applied beyond its statement: it approximates continuous functions on compact sets, and the argument needs functions on countable sets whose sums are different (E4) |
| Kipf and Welling 2017: the graph convolutional network | Section 2, Equation (2.3) | not their rule, except when adjacent nodes have equal degrees (E1) |
| Zaheer et al. 2017: sums as universal functions of sets | Section 4.1 | context. Lemma 5 extends it to multisets, with a proof of its own |
| Shervashidze et al. 2011: the WL subtree kernel | Sections 2 and 4.2 | correct |
| Cai et al. 1992, Douglas 2011, Evdokimov and Ponomarenko 1999: regular graphs as exceptions of the WL test | Section 4 | correct: two regular graphs with the same size and degree are never told apart ([`Gin.not_decidesAt_of_regular`](../../Gin/Powerful/Condition.lean#L182)) |

The other citations give context.

## 3. Errors and gaps in the paper

### E1. Section 2, Equation (2.3): the graph convolutional network

> In Graph Convolutional Networks (GCN) (Kipf & Welling, 2017), the element-wise *mean* pooling is used instead,
> and the AGGREGATE and COMBINE steps are integrated as follows:
> `h_v^(k) = ReLU(W · MEAN {h_u^(k-1), ∀ u ∈ 𝒩(v) ∪ {v}})`

The rule of Kipf and Welling divides the feature of a neighbor `u` by `√((d_u + 1)(d_v + 1))`, where `d` is the
degree, and not by `d_v + 1`. The two rules agree on every graph whose adjacent nodes have equal degrees
([`Gin.gcn_eq_gcnFeature`](../../Gin/LessPowerful/KipfWelling.lean#L37)). On other graphs the difference matters for the claims of Section 5: on a star with two
leaves and equal features, one layer of Kipf and Welling separates the center from a leaf, and Equation (2.3) never
does ([`Gin.gcnLayer_star`](../../Gin/LessPowerful/KipfWelling.lean#L87), [`Gin.gcnFeature_unlabeled`](../../Gin/LessPowerful/Structures.lean#L369)). So the claim of Section 5.2 that averaging fails on every
unlabeled graph is true of Equation (2.3) and of the mean aggregators, and not of the network of Kipf and Welling.
Section 7 says that its variant with the mean corresponds to the GCN "up to minor architecture modifications".
Equation (2.3) is the convolutional aggregator of Hamilton et al. (2017), "an inductive variant of the GCN approach",
whose authors note that it differs from the rule of Kipf and Welling by "a minor normalization constant".

Equation (2.3) also escapes one example of Section 5.2. Figure 3c is about networks that "aggregate neighbors first
before combining them with the central node", and the mean over the node and its neighbors at once can tell the two
centers apart ([`Gin.gcnFeature_figure3c`](../../Gin/LessPowerful/Structures.lean#L380)). The conclusion that the network of Equation (2.3) is less powerful than
the WL test holds ([`Gin.mean_max_less_powerful`](../../Gin/LessPowerful/Structures.lean#L326)), and so it does for that of Kipf and Welling, which is the same on
the two regular graphs of the example.

### E2. Appendix A, the proof of Lemma 2: one function for both graphs

> We show that on the same graph `G = G_1` or `G_2`, if WL node labels `l_v^(i) = l_u^(i)`, we always have GNN
> node features `h_v^(i) = h_u^(i)` for any iteration `i`. [...] This creates a valid mapping `φ` such that
> `h_v^(i) = φ(l_v^(i))` for any `v ∈ G`.

The induction compares two nodes of one graph, so it gives a function for `G_1` and one for `G_2`. The next step
applies the same `φ` to the equal multisets of labels of the two graphs. The same induction for a node of `G_1`
and a node of `G_2` gives one function on both, and the rest of the proof holds
([`Gin.feature_eq_of_label_eq`](../../Gin/Powerful/Upper.lean#L21), [`Gin.lemma2`](../../Gin/Powerful/Upper.lean#L38)).

### E3. Section 4.1: GIN and the conditions of Theorem 3

> we next develop a simple architecture, *Graph Isomorphism Network (GIN)*, that provably satisfies the conditions
> in Theorem 3.

The conditions ask for a function `f` on multisets that is injective. In GIN it is the sum of the features, which is
not injective on the multisets of vectors: `{x, x}` and `{2x}` have the same sum, and so have the empty multiset and
`{0}`, whatever `ε` and the perceptrons
([`Gin.gin_aggregate_not_injective`](../../Gin/Powerful/Network.lean#L200)). What Corollary 6 gives is that a whole layer is injective on the pairs of a
feature and a multiset that occur in graphs with bounded degrees and one-hot input features, for suitable perceptrons:
two nodes have the same feature exactly when they have the same label
([`Gin.gin_feature_eq_iff`](../../Gin/Powerful/Network.lean#L212)). This is enough for the conclusion of Theorem 3 on these graphs ([`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312)).

### E4. Sections 4.1, 4.2 and 5.1: universal approximation and injective functions

> We can use multi-layer perceptrons (MLPs) to model and learn `f` and `φ` in Corollary 6, thanks to the universal
> approximation theorem (Hornik et al., 1989; Hornik, 1991).

The theorem says that perceptrons approximate a continuous function uniformly on a compact set. The functions `f` and
`φ` of Corollary 6 are any functions on countable sets, and the claim needs sums that are different, on infinitely
many multisets when `𝒳` is infinite: no error of approximation is small enough for all of them.

- For a finite set of vectors and multisets of bounded size the claim is true. There are finitely many sums, so the
  different ones have a least distance, and a close enough approximation of `f` keeps them different. The paper does
  not have this step. The formalization has `f` and `φ` themselves, since a perceptron with two layers takes any
  values on a finite set
  ([`Gin.exists_isTwoLayerMLP_eqOn`](../../Gin/Powerful/Mlp.lean#L77)), so Lemma 5 and Corollary 6 hold with perceptrons in the place of `f` and `φ`
  ([`Gin.exists_mlp_sum`](../../Gin/Powerful/Mlp.lean#L112), [`Gin.exists_mlp_pair`](../../Gin/Powerful/Mlp.lean#L131)). This is the case of graphs with bounded degrees whose features
  take finitely many values, since then the features of every layer do too ([`Gin.finite_space`](../../Gin/Powerful/Countability.lean#L137)). For one-hot
  input features, it gives the power of GIN: with degrees at most `B` and any number of nodes in [`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312), and with one hidden feature for each
  node, on graphs with at most `B` nodes, in [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172).
- On an infinite countable set it is false for ReLU, which the
  [authors' code](https://github.com/weihua916/powerful-gnns/blob/master/models/mlp.py) uses: every perceptron with ReLU, whatever
  its size, has equal sums on two different multisets of two natural numbers ([`Gin.IsMLP.not_injective_sum`](../../Gin/Powerful/ReluLimits.lean#L88)). Amir et
  al. (2023) prove such failures, and show that analytic activation functions avoid them (Section 10).
- Section 4.2 says that GIN "provably generalizes the WL test". Corollary 6, from which this follows, is for
  multisets of bounded size, and the claim does not repeat the bound. With ReLU, no GIN has the power of the test on
  all graphs: for every choice of the perceptrons and of the number of layers there are two unlabeled graphs that the
  test tells apart at its first iteration and that the network maps to the same embedding
  ([`Gin.gin_not_all_graphs`](../../Gin/Powerful/ReluLimits.lean#L181)). The perceptrons must depend on a bound.

### E5. Section 5.2: "any unlabeled graph"

> The same argument can be applied to any unlabeled graph.

The argument is that the mean or the maximum of `f(a)` over the neighbors is `f(a)`. It needs a neighbor: an
isolated node has an empty neighborhood, whose mean and maximum are not defined. The claim holds for graphs
without isolated nodes ([`Gin.mean_max_unlabeled`](../../Gin/LessPowerful/Structures.lean#L98)). For Equation (2.3), which includes the node itself in the mean,
it holds for all graphs ([`Gin.closed_unlabeled`](../../Gin/LessPowerful/Structures.lean#L122), [`Gin.gcnFeature_unlabeled`](../../Gin/LessPowerful/Structures.lean#L369)).

### E6. Section 5.2, Figures 3a and 3b: the reasons for the sum

> In contrast, the sum aggregator still works because `½ (h_g + h_r)` and `⅓ (h_g + h_r + h_r)` are in general not
> equivalent.

These are the means, and their difference shows that the *mean* aggregator works, in accord with the caption of the
figure ("Max fails"). The sums are `h_g + h_r` and `h_g + 2 h_r`, which differ when `h_r ≠ 0`. Both facts are in
[`Gin.figure3b`](../../Gin/LessPowerful/Structures.lean#L246). For Figure 3a, "`2 · f(a)` and `3 · f(a)` give different values" when `f(a) ≠ 0` ([`Gin.figure3a`](../../Gin/LessPowerful/Structures.lean#L208)).

### E7. Corollary 8: the integer `k`

> `h(X_1) = h(X_2)` if and only if multisets `X_1` and `X_2` have the same distribution. That is, assuming
> `|X_2| ≥ |X_1|`, we have `X_1 = (S, m)` and `X_2 = (S, k · m)` for some `k ∈ ℕ_{≥1}`.

The multisets `{a, a, b, b}` and `{a, a, a, b, b, b}` have the same distribution, and `k` is `3/2`
([`Gin.corollary8_integer`](../../Gin/LessPowerful/Mean.lean#L185)). The first sentence is right, and the second one is right for a rational number `k ≥ 1`
([`Gin.corollary8`](../../Gin/LessPowerful/Mean.lean#L174)). An integer exists exactly when `|X_1|` divides `|X_2|` ([`Gin.SameDistribution.exists_nsmul_iff`](../../Gin/LessPowerful/Mean.lean#L197)).

The proof starts with the same slip ("without loss of generality, let us assume `X_1 = (S, m)` and
`X_2 = (S, k · m)`"). It is repaired by comparing both multisets with a common repetition: when `X_1` and `X_2` have
the same distribution, `|X_2|` copies of `X_1` and `|X_1|` copies of `X_2` are the same multiset, and the paper's
computation shows that the mean of each is the mean of this repetition ([`Gin.meanPool_eq_of_sameDistribution`](../../Gin/LessPowerful/Mean.lean#L73)).

### E8. Corollary 8: the bound on the sizes and the function `f`

> Because the cardinality of multisets `X` is bounded, there exists a number `N ∈ ℕ` so that `|X| < N` for all `X`.
> Then an example of such `f` is `f(x) = N^(-2 Z(x))`.

The statement has no bound on the sizes, and the proof gives no reason why this `f` works.

- With the bound, the paper's function works ([`Gin.corollary8_bounded`](../../Gin/LessPowerful/Mean.lean#L113)): equal means give equal sums over the
  common repetition, whose multiplicities are less than `N²`, so they are the digits of the sum in the base `N²`.
- Without the bound, it does not. With `N = 2` and elements that `Z` sends to `0`, `1` and `2`, the values of `f` are
  `1`, `1/4` and `1/16`, and both `{0, 1, 2}` and `{0, 1, 1, 1}` have the mean `7/16`. Every `N ≥ 2` fails in this
  way as soon as `𝒳` has three elements: the values of `f` are distinct rational numbers, so the middle one is the
  mean of some number of copies of the other two.
- The statement is true without the bound, for another function: the logarithm of a different prime number for each
  element ([`Gin.corollary8`](../../Gin/LessPowerful/Mean.lean#L174)). Equal sums of logarithms are equal products of primes.

### E9. Section 7: "the theoretically most powerful GNN"

> First, both the theoretically most powerful GNN, i.e. GIN-ε and GIN-0, are able to almost perfectly fit all the
> training sets.

The same section says that GIN-0, with `ε = 0`, is "slightly less powerful", with the footnote "There exist certain
(somewhat contrived) graphs that GIN-ε can distinguish but GIN-0 cannot". The footnote is right, and the paper gives
no example. Two cycles with four nodes, with the features `a, b, a, b` and `a, a, b, b` in the order of the cycle, are
one: the WL test and a GIN with `ε = √2` tell them apart, and no GIN-0 does, with any functions in the place of the
perceptrons and any readout ([`Gin.gin_zero_less_powerful`](../../Gin/Experiments.lean#L108), [`Gin.decidesAt_cycles`](../../Gin/Experiments.lean#L93)). GIN-0 is thus strictly less
powerful than the test.

### E10. Details of the proofs

- Lemmas 4 and 5, Corollaries 6, 8 and 9: the mapping `Z : 𝒳 → ℕ` must be injective. The text says only that there is
  a mapping.
- Corollary 6 needs `N ≥ 2`, for `f(c) ≠ f(c')`. With multisets that are all empty, `|X| < N` allows `N = 1`, and
  then `f` is constant.
- Lemma 4: "the mapping from `g(X)` to `X` is injective because `g` is a well-defined function". A function `g`
  that is not injective gives no mapping from `g(X)` to `X`. What is meant is that the range of `g` is no larger than
  its domain. The lemma is about functions of multisets, and a layer (2.1) also depends on the feature of the node:
  the proof is the same for pairs ([`Gin.lemma4`](../../Gin/Powerful/Countability.lean#L119)).
- Lemma 7: "`Wx` are either positive or negative" leaves out zero, for which both sums are zero.
- Section 5 says that networks with perceptrons with one layer are less powerful than the WL test, and Lemma 7 is
  about two multisets. The conclusion needs two graphs, and they exist ([`Gin.perceptron_less_powerful`](../../Gin/LessPowerful/Perceptrons.lean#L115)).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 4.1, `f` and `φ` as perceptrons | the features take finitely many values, as the one-hot encodings that the section has for the input | the natural numbers, with ReLU (E4) | `S.Finite` in [`Gin.exists_mlp_sum`](../../Gin/Powerful/Mlp.lean#L112), one-hot encodings of `m` values in [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172) |
| Section 4.2, GIN "provably generalizes the WL test" | the graphs have bounded degrees, and the perceptrons depend on the bound; Corollary 6 has the bound, and the claim does not repeat it | for each GIN with ReLU, two unlabeled graphs (E4) | `(G.neighborSet v).ncard ≤ B` in [`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312), `Fintype.card V ≤ B` in [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172) |
| Section 5.2, "any unlabeled graph" | no isolated node, for the mean and the maximum over the neighbors | an isolated node, whose mean is not defined (E5) | `h₁`, `h₂` in [`Gin.mean_max_unlabeled`](../../Gin/LessPowerful/Structures.lean#L98) |
| Section 5.2, "`2 · f(a)` and `3 · f(a)` give different values" | `f(a) ≠ 0` | `f = 0` (E6) | the hypothesis on `f a` in [`Gin.figure3a`](../../Gin/LessPowerful/Structures.lean#L208) |
| Corollaries 8 and 9 | the multisets are not empty | the mean and the maximum of the empty multiset are not defined | `X₁ ≠ 0`, `X₂ ≠ 0` |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemma 2 | the graphs are not isomorphic: it follows from the different embeddings | left out of [`Gin.lemma2`](../../Gin/Powerful/Upper.lean#L38), kept in the Challenge |

Some Lean statements are more general than the paper's:

- the features of the layers are in any types, and not only in vector spaces, in Lemma 2, Theorem 3 and Lemma 4;
- the embedding in Lemma 2 and Theorem 3 can have any dimension or values;
- the aggregators of Section 5 have any function to combine, and any function `f` before the pooling.

## 6. How the formalization reads the paper

- A graph is a simple graph on a finite type of nodes, with a feature for each node. Neighborhoods are multisets,
  and may be empty.
- A GNN is a sequence of functions `AGGREGATE` and `COMBINE` ([`Gin.GNN`](../../palomar/Gin/Challenge.lean#L85)). The layers are numbered from `0` in Lean,
  so `aggregate k` is the paper's `AGGREGATE^(k+1)`. A network whose mean or maximum is over the node and its
  neighbors, as in Equation (2.3), is one that keeps the multiset of the neighbors and pools in `COMBINE`
  ([`Gin.closedMeanGNN`](../../palomar/Gin/Challenge.lean#L198), [`Gin.gcnFeature_eq_feature`](../../Gin/Preliminaries.lean#L162)).
- The WL test has any injective hash function at each iteration ([`Gin.WLTest`](../../palomar/Gin/Challenge.lean#L124)), which is the paper's "hashes the
  aggregated labels into *unique* new labels". The decision does not depend on the choice ([`Gin.WLTest.decidesAt_congr`](../../Gin/Preliminaries.lean#L246)).
  The paper's features and labels are the same at the start; here the first label is an injective function of the
  feature.
- "The labels of the nodes between the two graphs differ" means that the multisets of the labels differ, as in the
  proof of Lemma 2.
- "Maximally powerful" (Section 3): two nodes have the same feature only if their rooted subtrees have the same
  structure. This holds for every number of layers if and only if each layer is injective on the pairs that occur in
  graphs ([`Gin.maximal_iff_injective`](../../Gin/Powerful/Condition.lean#L71)), and then the first aggregation is injective on all multisets
  ([`Gin.injective_of_maximal`](../../Gin/Powerful/Condition.lean#L105)).
- "A sufficient number of GNN layers" in Theorem 3: any number that is at least the iteration at which the test
  decides. For the test, `|V_1| + |V_2|` iterations are enough
  ([`Gin.exists_decidesAt_le`](../../Gin/Powerful/Condition.lean#L254)), so that `2 B` layers are, for graphs with at most `B` nodes ([`Gin.theorem3_depth`](../../Gin/Powerful/Condition.lean#L319)).
- "Bounded size": at most `B` elements, for a given `B`. For the neighborhoods in a graph, this is a bound on the
  degrees. "Unique": injective on the multisets, or pairs, of bounded
  size. "Any multiset function `g`" in Lemma 5 and Corollary 6: any function of these multisets.
- `ℝ^n` in Lemma 5 and Corollaries 6 and 8: the function `f` exists for every `n ≥ 1`. `ℝ^∞` in Corollary 9 is the
  space of all sequences of real numbers. The maximum is over each coordinate.
- "Same distribution": the same proportion of each element.
- MLPs in the theorems on GIN have two layers, ReLU and any width ([`Gin.IsTwoLayerMLP`](../../palomar/Gin/Challenge.lean#L215)). One perceptron computes
  `f^(k+1) ∘ φ^(k)`, as the paper says, by interpolation on a finite set. That perceptrons of any depth are closed
  under composition is [`Gin.IsMLP.comp`](../../Gin/Powerful/Mlp.lean#L101).
- "Generalizes the WL test and the WL subtree kernel" (Section 4.2): the embedding by GIN separates two graphs
  exactly when the test does ([`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172)), and, for suitable perceptrons, the inner product of the embeddings is
  the kernel too ([`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312)).
- "Maximum discriminative power among GNNs" (Section 4.1): on graphs with at most `B` nodes, GIN separates every two
  graphs that some GNN with the same input and the same number of layers separates
  ([`Gin.gin_maximally_powerful`](../../Gin/Powerful/Network.lean#L251)).
- "The 1-layer perceptron (even with the bias term) is not a universal approximator of multiset functions" (Section
  5.1): a function of
  multisets that the sum of such a perceptron, followed by an affine map or by another one, does not approximate
  ([`Gin.perceptron_not_universal`](../../Gin/LessPowerful/Perceptrons.lean#L167)).
- "Mean can recover sum, but max-pooling cannot", with degrees as features (Section 5.2): a network that averages
  computes every network that sums ([`Gin.mean_recovers_sum`](../../Gin/LessPowerful/Degrees.lean#L27)), and every network that takes maxima confuses two nodes
  whose neighbors have degrees with different sums ([`Gin.max_not_recovers_sum`](../../Gin/LessPowerful/Degrees.lean#L73)).
- "When node features are diverse and rarely repeat, the mean aggregator is as powerful as the sum aggregator"
  (Section 5.3): a suitable mean is injective on multisets without repetition ([`Gin.meanPool_injOn_nodup`](../../Gin/LessPowerful/Mean.lean#L219)).
- Mean aggregation "fail[s] to capture any structures of the unlabeled graphs" (Section 7): with a mean as readout
  too, as in the experiments on social networks, all these graphs have the same embedding
  ([`Gin.mean_readout_unlabeled`](../../Gin/LessPowerful/Structures.lean#L167)).
- Labels that "are essentially one-hot encodings and thus cannot capture the similarity between subtrees" (Section
  4): the inner product of two encodings says only whether the labels are equal ([`Gin.oneHot_dotProduct`](../../Gin/Powerful/Sum.lean#L202)).
- Figure 2: the ranking compares, over all functions `f`, which multisets an aggregator separates
  ([`Gin.aggregators_capture`](../../Gin/LessPowerful/Max.lean#L75), [`Gin.aggregators_ranking`](../../Gin/LessPowerful/Max.lean#L115)).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| [`Gin.lemma2`](../../Gin/Powerful/Upper.lean#L38) | the induction compares nodes of the same graph | the same induction for nodes of both graphs | the function `φ` must be the same for the two graphs | E2 |
| [`Gin.lemma4`](../../Gin/Powerful/Countability.lean#L119) | the range of a function of multisets | the range of a function of pairs of a feature and a multiset | a layer (2.1) also depends on the feature of the node | E10 |
| [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172) | GIN satisfies the conditions of Theorem 3 | Theorem 3 is applied to a network with injective functions, whose features GIN encodes on graphs with bounded degrees, by Corollary 6 | the sum in GIN is not injective on all multisets | E3 |
| [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172), [`Gin.exists_mlp_sum`](../../Gin/Powerful/Mlp.lean#L112), [`Gin.exists_mlp_pair`](../../Gin/Powerful/Mlp.lean#L131) | the universal approximation theorem | exact interpolation at finitely many points | an approximation gives functions close to `f` and `φ`, and not these functions, which the claims on them and the kernel need. The interpolation is in the same cited work | E4 |
| [`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312) | it follows from Theorem 3 and Corollary 6 | the perceptrons compute one-hot encodings of the labels, whose sums are injective for the reason that the paper gives for the first layer | the codes of Corollary 6 are not orthonormal, so their inner products do not count the pairs of equal labels | |
| [`Gin.corollary8`](../../Gin/LessPowerful/Mean.lean#L174) | `X_2 = (S, k · m)` for an integer `k`; `f(x) = N^(-2 Z(x))` | the common repetition of the two multisets; `f(x)` is the logarithm of a prime number | the integer need not exist, and the paper's `f` fails without a bound. It is in [`Gin.corollary8_bounded`](../../Gin/LessPowerful/Mean.lean#L113) | E7, E8 |

For the claims that the paper states without an argument, the formalization proves them as follows:

| Claim | Argument |
| --- | --- |
| The features depend on the `k`-hop neighborhood | induction on the number of layers |
| The test does not distinguish regular graphs of the same degree and size | all the nodes have the same label, by induction |
| The number of iterations that is enough | an iteration that splits no class is followed by no other split |
| ReLU perceptrons fail on infinite sets and on graphs of all sizes | on large natural numbers they are affine, and the layers of GIN are polynomials in the size of a complete graph. Two disjoint unions of complete graphs have sizes with equal sums of every polynomial up to a degree, by Prouhet's construction |
| A bias makes a perceptron with one layer injective on a finite set | one unit for each element, by the independence of ramps |
| Perceptrons with one layer and no bias are less powerful than the test | two graphs with eight nodes whose features stay multiples of one vector, with the same factors: a tree, and a star with a triangle |
| The example for GIN-0 | with `ε = 0` a node and its neighbor of the other feature can be exchanged |

## 8. What each result depends on

Every result uses only Lean's standard axioms. [`External.Hornik1989.theorem2_5`](../../Gin/External/Hornik1989/Interpolation.lean#L108) is used by the results that need
perceptrons with given values: [`Gin.exists_isTwoLayerMLP_eqOn`](../../Gin/Powerful/Mlp.lean#L77), [`Gin.exists_mlp_sum`](../../Gin/Powerful/Mlp.lean#L112), [`Gin.exists_mlp_pair`](../../Gin/Powerful/Mlp.lean#L131),
[`Gin.exists_gin_feature_eq`](../../Gin/Powerful/Network.lean#L54), [`Gin.gin_feature_eq_iff`](../../Gin/Powerful/Network.lean#L212), [`Gin.gin_power`](../../Gin/Powerful/Network.lean#L172), [`Gin.gin_maximally_powerful`](../../Gin/Powerful/Network.lean#L251),
[`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312), [`Gin.exists_perceptron_injOn`](../../Gin/LessPowerful/Perceptrons.lean#L141) and [`Gin.gin_zero_less_powerful`](../../Gin/Experiments.lean#L108). The numbered results of the paper
use Mathlib and the library only. `lake env lean scripts/Audit.lean` prints the table with one row for each claim.

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each proof uses with those that
the paper's argument uses. The differences are recorded, with their reasons, in
[`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- Empirical results: the experiments of Section 7, and the statements on accuracy, generalization and underfitting.
- Expectations without a precise statement: that embeddings by perceptrons with one layer "may not adequately capture
  structural similarity" (Section 5.1), and that the mean may perform well when the distribution matters more than the
  structure (Section 5.3).
- Statements about other architectures and earlier work (Sections 5.5 and 6), and the citations that give context.

## 10. The paper in the literature

Searched on 2026-12-26: arXiv, the page of the paper on OpenReview (an archived copy, without the reviews), the
issues of its code repository, works that cite it, the Palomar registry, and the web for corrections and
formalizations. No erratum was found, and no later version than the third. The works below are the closest to the
claims that are formalized, among a very large number that build on the paper.

### Before the paper

- Weisfeiler and Lehman (1968) give the refinement of labels, and
  [Shervashidze et al.](https://www.jmlr.org/papers/v12/shervashidze11a.html) (JMLR 2011) the kernel that counts
  equal labels. The paper turns the test into the measure of the power of networks.
- [Zaheer et al.](https://arxiv.org/abs/1703.06114) (NIPS 2017) prove that every function of the sets of a countable
  universe is a function of a sum over the elements. Lemma 5 does this for multisets of bounded size.
- [Kipf and Welling](https://arxiv.org/abs/1609.02907) (ICLR 2017) compare their network with the
  Weisfeiler–Lehman algorithm informally, as a differentiable form of it, and
  [Hamilton, Ying and Leskovec](https://arxiv.org/abs/1706.02216) (NIPS 2017) relate GraphSAGE to the test.
- [Hornik, Stinchcombe and White](https://doi.org/10.1016/0893-6080(89)90020-8) (1989): Section 2.

### Concurrent work

[Morris et al.](https://arxiv.org/abs/1810.02244) (AAAI 2019; first version of 4 October 2018, three days after the
paper's) prove the same upper bound, and that for each labeled graph there are weights with which a network has the
power of the test. Their weights depend on the graph. Theorem 3 needs no weights, and the perceptrons of
[`Gin.gin_kernel`](../../Gin/Powerful/Network.lean#L312) serve all the graphs up to a degree. They also define networks after the higher-dimensional forms of the
test.

### Since the paper

On perceptrons as injective functions of multisets (E4):

- [Amir et al.](https://arxiv.org/abs/2306.06529) (NeurIPS 2023) prove that sums of features computed by a layer with
  an analytic activation function that is not a polynomial are injective on multisets of bounded size, for almost all
  weights, and that those of networks with a piecewise linear activation never are on an open set, or on the vectors
  with integer entries. Networks in the form of GIN with analytic activation functions and almost all weights then
  have the power of the test on graphs of bounded size.
- [Khalife and Basu](https://arxiv.org/abs/2307.04661) (preprint of 2023) prove that for each network with
  piecewise polynomial activation functions there are two trees of depth two whose roots it cannot distinguish. This
  is close to [`Gin.gin_not_all_graphs`](../../Gin/Powerful/ReluLimits.lean#L181), which has disjoint unions of complete graphs and Equation (4.2).
- [Bravo, Kozachinskiy and Rojas](https://arxiv.org/abs/2402.03966) (ICML 2024) prove that one feature and one
  parameter are enough for the power of the test, for graphs of all sizes, with any analytic activation function that
  is not a polynomial.
- [Aamand et al.](https://arxiv.org/abs/2211.03232) (NeurIPS 2022) bound the size of networks with ReLU that simulate
  the test on graphs with `n` nodes, with few parameters and with randomness, and give lower bounds.
- [Corso et al.](https://arxiv.org/abs/2004.05718) (NeurIPS 2020) prove that multisets of `n` real numbers need at
  least `n` continuous aggregators, so that Lemma 5 does not extend to continuous features with one.

On the test and the aggregators:

- [Barceló et al.](https://openreview.net/forum?id=r1lZ7AEKvB) (ICLR 2020) characterize the classifiers in
  first-order logic that these networks express, and those that they express with readouts. They note that Lemma 5 and
  Corollary 6 need a bound on the sizes, and use prime numbers to do without it.
- [Grohe](https://arxiv.org/abs/2104.14624) (LICS 2021) surveys the relation of networks, logic and the test, and
  gives one recurrent network with sums for all the iterations on graphs with at most `n` nodes.
- [Geerts, Mazowiecki and Pérez](https://proceedings.mlr.press/v139/geerts21a.html) (ICML 2021) treat both forms of
  the graph convolutional network (E1). With the mean over the closed neighborhood, `t` layers separate no more nodes
  than `t` iterations of the test. The network of Kipf and Welling can be one iteration ahead, since its rule uses the
  degrees. Neither simulates the test: for the second, their example (Proposition 18) is an edge whose nodes have
  different labels, which one layer maps to the same feature. With a weight `p` between `0` and `1` for the node
  itself, networks do simulate it, on a given labeled graph: with sums and perceptrons with one layer and a bias
  (Theorem 11), a form of GIN with `ε = p - 1`, and with the normalization of Kipf and Welling (Proposition 19).
- [Rosenbluth, Toenshoff and Grohe](https://arxiv.org/abs/2302.11603) (2023) prove that some functions that networks
  with means or maxima compute exactly are not approximated by any network with sums on graphs of all sizes. The
  ranking of Figure 2 is about telling multisets apart, and not about approximating functions.
- [Zhang and Xie](https://arxiv.org/abs/1907.02204) (IJCAI 2020) prove an analogue of Corollary 8 for weighted
  averages by attention. Their Theorem 1 has the integer factor of E7.

No work was found that points out the integer of Corollary 8, or that gives two graphs for the footnote on GIN-0.

### Formalizations

This work uses none of these:

- PaperLib, in [formal-papers](https://github.com/google-deepmind/formal-papers) of Google DeepMind (Lean 4, first
  committed on 4 December 2026), has in `MessagePassing.lean` both directions of the relation with the test, after
  Morris et al.: the upper bound, and for every finite family of graphs a network with perceptrons with ReLU that has
  the labels of the test. Its messages depend on both ends of an edge, which is not the form of GIN. It has
  the sum and the mean as readouts, for the upper bound, and nothing on injective readouts, on the kernel, or on means
  and maxima as aggregators.
- [lutar-lean](https://github.com/szl-holdings/lutar-lean) cites the paper, with a bound that assumes that the
  network factors through the labels.
- [cslib-frontier](https://github.com/cslib-community/cslib-frontier) (Lean 4) has the stable coloring, the
  soundness of the test, that `|V_1| + |V_2|` iterations decide, that regular graphs with the same size and degree are
  not told apart, and the higher-dimensional forms. [planar-wl-lean](https://github.com/pedromontealegre/planar-wl-lean) (Lean 4) treats its
  higher-dimensional forms on planar graphs.
- Universal approximation is formalized in the
  [Archive of Formal Proofs](https://www.isa-afp.org/entries/Sigmoid_Universal_Approximation.html) (Isabelle, on an
  interval) and in several Lean repositories. None was found with the interpolation of Hornik, Stinchcombe and White.

## 11. What's next

### Open directions

- For which `ε` a GIN has the power of the test. Corollary 6 has the irrational numbers, and `ε = 0` fails
  ([`Gin.gin_zero_less_powerful`](../../Gin/Experiments.lean#L108)). Theorem 11 of Geerts et al. has values between `-1` and `0`, rational ones included,
  for a given graph. No statement for each `ε`, the other integers in particular, was found, nor a description of the
  labeled graphs that GIN-0 confuses.
- Uncountable features and the distance between the embeddings of different graphs are questions of the paper
  (Section 4). For the first, Amir et al. treat compact sets and analytic activation functions. For the second, the
  statement to aim for is a lower bound of the distance of two embeddings by a distance of the graphs.
- Other aggregators (Section 5.5). For averages by attention, the form of Corollary 8 with a rational factor is the
  one to state.
- Perceptrons with one layer and a bias. A layer of this kind has different sums on the multisets of a finite set
  ([`Gin.exists_perceptron_injOn`](../../Gin/LessPowerful/Perceptrons.lean#L141)). Theorem 11 of Geerts et al. gives networks with such layers the power of the
  test on a given graph, and Morris et al. have a result of this kind. A statement with one network for all the graphs
  up to a degree is the one to add.

### Simpler proofs

- Lemma 5, without a bound on the sizes and with the same number of steps: with `f(x)` the logarithm of a prime
  number `p_{Z(x)}`, the sum is the logarithm of a product of primes, and unique factorization gives the multiset.
  The library has the step ([`Finsupp.eq_of_sum_mul_log_prime_eq`](../../Gin/Basic/NumberTheory/DigitSums.lean#L94)). Barceló et al. use prime numbers for this.
- Lemma 4: the multisets with at most `k` elements are the images of the sequences with at most `k` elements, a
  countable union of countable sets. The sorting and the dummy element are not needed. The library has the paper's
  argument.
- Lemma 2 and Theorem 3 have one core: the feature is a function of the label, and an injective one when the layers
  are injective. One induction gives both.

### The formalization

- [`Gin/Basic/`](../../Gin/Basic) has general facts that could go to Mathlib: a finite combination of powers of a base,
  or of logarithms of primes, determines its coefficients; two lists of natural numbers with the same length and the
  same sum of every polynomial of a given degree (Prouhet's construction); and the finitely many multisets of bounded
  size with elements in a finite set.
- [`Gin/External/Hornik1989/`](../../Gin/External/Hornik1989) has exact interpolation by networks with one hidden
  layer, for squashing functions and for ReLU, for other formalizations that need perceptrons with given values.
- [`Gin.exists_decidesAt_le`](../../Gin/Powerful/Condition.lean#L254) has the number `|V_1| + |V_2|`. As long as the test does not separate two graphs, their
  sets of labels are equal, so that `|V_1|` iterations should be enough.
- The theorem of Geerts, Mazowiecki and Pérez on the network of Kipf and Welling, and that of Amir et al. on analytic
  activation functions, could start from [`Gin.GNN`](../../palomar/Gin/Challenge.lean#L85) and [`Gin.WLTest`](../../palomar/Gin/Challenge.lean#L124).
