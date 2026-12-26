module

public import Gin.Experiments
public import Gin.LessPowerful.Degrees
public import Gin.LessPowerful.KipfWelling
public import Gin.LessPowerful.Max
public import Gin.LessPowerful.Mean
public import Gin.LessPowerful.Perceptrons
public import Gin.LessPowerful.Structures
public import Gin.Powerful.Condition
public import Gin.Powerful.Countability
public import Gin.Powerful.Network
public import Gin.Powerful.ReluLimits
public import Gin.Powerful.Sum
public import Gin.Powerful.Upper
public import Gin.Preliminaries

/-! # Xu, Hu, Leskovec, Jegelka 2019: the proofs of the statements of record

Restates each theorem of the Challenge word for word, in the namespace `GinChallenge`, and proves it
from the library. -/

@[expose] public section

namespace GinChallenge

open Gin Finset Matrix

section Test

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]

/-- **The test is sound.** The Weisfeiler–Lehman test never decides that two isomorphic graphs are not
isomorphic. -/
theorem wl_isomorphic {𝒳 : Type} (T : WLTest 𝒳) {G₁ : SimpleGraph V₁} {x₁ : V₁ → 𝒳}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → 𝒳} (h : Isomorphic G₁ x₁ G₂ x₂) (k : ℕ) :
    ¬ T.DecidesAt k G₁ x₁ G₂ x₂ :=
  T.not_decidesAt_of_isomorphic h k

/-- **The hash functions do not matter.** Two tests, with their own injective hash functions, make the
same decision at each iteration. -/
theorem wl_hash {𝒳 : Type} (T T' : WLTest 𝒳) (k : ℕ) (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳)
    (G₂ : SimpleGraph V₂) (x₂ : V₂ → 𝒳) :
    T.DecidesAt k G₁ x₁ G₂ x₂ ↔ T'.DecidesAt k G₁ x₁ G₂ x₂ :=
  WLTest.decidesAt_congr T T' k G₁ x₁ G₂ x₂

/-- **Section 4, the number of iterations.** On graphs with at most `B` nodes, the Weisfeiler–Lehman
test makes its decision within `2 B` iterations. In Theorem 3 the paper asks for "a sufficient number of GNN
layers", without a number. -/
theorem wl_iterations {𝒳 : Type} (T : WLTest 𝒳) {B : ℕ} (h₁ : Fintype.card V₁ ≤ B)
    (h₂ : Fintype.card V₂ ≤ B) (G₁ : SimpleGraph V₁) (x₁ : V₁ → 𝒳) (G₂ : SimpleGraph V₂)
    (x₂ : V₂ → 𝒳) (h : ∃ k, T.DecidesAt k G₁ x₁ G₂ x₂) :
    ∃ k ≤ 2 * B, T.DecidesAt k G₁ x₁ G₂ x₂ :=
  (exists_decidesAt_le T G₁ x₁ G₂ x₂ h).imp fun _ hk => ⟨hk.1.trans (by omega), hk.2⟩

/-- **Lemma 2.** If a graph neural network with `K` layers maps two non-isomorphic graphs to different
embeddings, then the Weisfeiler–Lehman test also decides that they are not isomorphic, at the
iteration `K`. -/
theorem lemma2 {H : ℕ → Type} (T : WLTest (H 0)) (N : GNN H) {K n : ℕ}
    (readout : Multiset (H K) → Fin n → ℝ) {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0} (_hG : ¬ Isomorphic G₁ x₁ G₂ x₂)
    (h : N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂) : T.DecidesAt K G₁ x₁ G₂ x₂ :=
  Gin.lemma2 T N readout h

/-- **Theorem 3.** Let the functions `f` that aggregate the features of the neighbors and the functions
`φ` that combine the result with the feature of the node be injective, and the readout too. If the
Weisfeiler–Lehman test decides that two graphs are not isomorphic at the iteration `k`, then the
network with any number `K ≥ k` of layers maps them to different embeddings. -/
theorem theorem3 {H : ℕ → Type} (T : WLTest (H 0)) (N : GNN H)
    (hf : ∀ k, Function.Injective (N.aggregate k))
    (hφ : ∀ k, Function.Injective fun p : H k × N.A k => N.combine k p.1 p.2)
    {k K n : ℕ} (hK : k ≤ K) (readout : Multiset (H K) → Fin n → ℝ)
    (hr : Function.Injective readout) {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0}
    {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0} (h : T.DecidesAt k G₁ x₁ G₂ x₂) :
    N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂ :=
  Gin.theorem3 T N hf hφ hK readout hr h

/-- **Lemma 4.** If the space of the input features is countable, then so is the space of the features
that each layer computes: the range of the layer on neighborhoods of bounded size, and the set of the
features of all the nodes of all the finite graphs. -/
theorem lemma4 {H : ℕ → Type} [Countable (H 0)] (N : GNN H) (k : ℕ) :
    (∀ B, (N.space B k).Countable) ∧
      {h | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → H 0) (v : V),
        N.feature G x k v = h}.Countable :=
  Gin.lemma4 N k

end Test

section Network

variable {𝒳 : Type}

/-- **Lemma 5.** On a countable `𝒳` there is `f` such that the sum `∑ x ∈ X, f x` is different for each
multiset `X` of bounded size, and every function `g` of such multisets is `φ (∑ x ∈ X, f x)` for some
`φ`. -/
theorem lemma5 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ f : 𝒳 → Fin n → ℝ, Set.InjOn (sumPool f) {X | X.card ≤ B} ∧
      ∀ {β : Type} [Nonempty β] (g : Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ X, X.card ≤ B → g X = φ (sumPool f X) :=
  Gin.lemma5 hn B

/-- **Corollary 6.** On a countable `𝒳` there is `f` such that, for infinitely many `ε`, all the
irrational numbers among them, `(1 + ε) f c + ∑ x ∈ X, f x` is different for each pair of an element `c`
and a multiset `X` of bounded size, and every function `g` of such pairs is
`φ ((1 + ε) f c + ∑ x ∈ X, f x)` for some `φ`. -/
theorem corollary6 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ (f : 𝒳 → Fin n → ℝ) (S : Set ℝ), S.Infinite ∧ {ε | Irrational ε} ⊆ S ∧ ∀ ε ∈ S,
      Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • f p.1 + sumPool f p.2) {p | p.2.card ≤ B} ∧
      ∀ {β : Type} [Nonempty β] (g : 𝒳 → Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ c X, X.card ≤ B → g c X = φ ((1 + ε) • f c + sumPool f X) :=
  Gin.corollary6 hn B

/-- **Section 4.2, the power of GIN.** Let the node features be one-hot encodings of `m` values, and
let each `ε^(k)` be irrational. There are multi-layer perceptrons with two layers such that, for all
graphs with at most `B` nodes and every number `K` of layers, GIN maps two graphs to different embeddings
if and only if the Weisfeiler–Lehman test decides within `K` iterations that they are not isomorphic.
The networks have one hidden feature for each node. -/
theorem gin_power {m : ℕ} (T : WLTest (Fin m)) (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔
          ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) :=
  Gin.gin_power T B hε

/-- **Section 4.1, GIN is maximally powerful.** With one-hot encodings of `m` values and irrational
`ε^(k)`, there are perceptrons such that GIN tells apart every two graphs with at most `B` nodes that any
graph neural network with the same input and the same number of layers tells apart, whatever its layers and
its readout. -/
theorem gin_maximally_powerful {m : ℕ} (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ mlp : ∀ k, (Fin (width m (fun _ => 1) k) → ℝ) → Fin (width m (fun _ => 1) (k + 1)) → ℝ,
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m), Fintype.card V₁ ≤ B → Fintype.card V₂ ≤ B →
        ∀ {H : ℕ → Type} (N : GNN H) (e : Fin m → H 0) {K : ℕ} {β : Type}
          (readout : Multiset (H K) → β),
          N.embed readout G₁ (fun v => e (x₁ v)) ≠ N.embed readout G₂ (fun v => e (x₂ v)) →
          ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) :=
  Gin.gin_maximally_powerful B hε

/-- **Section 4.2, no GIN for all graphs.** For every GIN whose perceptrons have rectified linear units,
whatever their size, and for every number of layers, there are two graphs, with one feature at all the
nodes, that the network maps to the same embedding and that the Weisfeiler–Lehman test tells apart at the
first iteration. Without any bound on the graphs, `gin_power` and `gin_kernel` are false. -/
theorem gin_not_all_graphs {d : ℕ → ℕ} (ε : ℕ → ℝ)
    {mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ} (hmlp : ∀ k, IsMLP (mlp k)) (a : Fin (d 0) → ℝ)
    (K : ℕ) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      (∀ {𝒳 : Type} (T : WLTest 𝒳) (b : 𝒳), T.DecidesAt 1 G₁ (fun _ => b) G₂ fun _ => b) ∧
      ginEmbed ε mlp K G₁ (fun _ => a) = ginEmbed ε mlp K G₂ fun _ => a :=
  Gin.gin_not_all_graphs ε mlp a hmlp K

/-- **Section 4.2, the test and the subtree kernel.** With the same inputs as in `gin_power`, there are
perceptrons such that, for all graphs with degrees at most `B` and any number of nodes, GIN maps two
graphs to different embeddings if and only if the Weisfeiler–Lehman test decides within `K` iterations
that they are not isomorphic, and the inner product of their embeddings is the Weisfeiler–Lehman subtree
kernel. -/
theorem gin_kernel {m : ℕ} (T : WLTest (Fin m)) (B : ℕ) {ε : ℕ → ℝ} (hε : ∀ k, Irrational (ε k)) :
    ∃ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (width m d k) → ℝ) → Fin (width m d (k + 1)) → ℝ),
      (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (x₁ : V₁ → Fin m)
        (G₂ : SimpleGraph V₂) (x₂ : V₂ → Fin m) (K : ℕ),
        (∀ v, (G₁.neighborSet v).ncard ≤ B) → (∀ v, (G₂.neighborSet v).ncard ≤ B) →
        (ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) ↔ ∃ k ≤ K, T.DecidesAt k G₁ x₁ G₂ x₂) ∧
        ∑ k, ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) k ⬝ᵥ
            ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v)) k = T.kernel K G₁ x₁ G₂ x₂ :=
  Gin.gin_kernel T B hε

end Network

section LessPowerful

/-- **Lemma 7.** There are two different finite multisets `X₁` and `X₂` such that
`∑ x ∈ X₁, ReLU(W x) = ∑ x ∈ X₂, ReLU(W x)` for every linear map `W`. The entries of their elements can be
positive. -/
theorem lemma7 (m : ℕ) : ∃ X₁ X₂ : Multiset (Fin m → ℝ), X₁ ≠ X₂ ∧ (∀ x ∈ X₁ + X₂, ∀ i, 0 < x i) ∧
    ∀ (n : ℕ) (W : Matrix (Fin n) (Fin m) ℝ),
      sumPool (fun x => relu (W *ᵥ x)) X₁ = sumPool (fun x => relu (W *ᵥ x)) X₂ :=
  Gin.lemma7 m

/-- **Section 5, less powerful than the test.** There are two graphs, whose nodes have the features `y`
and `2 y`, that the Weisfeiler–Lehman test tells apart when `y ≠ 0`, and that no network with perceptrons
with one layer and no bias in the place of the multi-layer perceptrons of GIN tells apart, whatever `ε`,
the weights, the number of layers and the readout. -/
theorem perceptron_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V) (t : V → ℕ),
    (∀ v, t v = 1 ∨ t v = 2) ∧
    (∀ {m : ℕ} (y : Fin m → ℝ), y ≠ 0 → ∀ T : WLTest (Fin m → ℝ),
      T.DecidesAt 1 G₁ (fun v => (t v : ℝ) • y) G₂ fun v => (t v : ℝ) • y) ∧
    ∀ {d : ℕ → ℕ} (ε : ℕ → ℝ) (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (y : Fin (d 0) → ℝ)
      (K : ℕ), nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₁ (fun v => (t v : ℝ) • y) K) =
        nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₂ (fun v => (t v : ℝ) • y) K) :=
  Gin.perceptron_less_powerful

/-- **Section 5.2, mean and max-pooling.** On graphs without isolated nodes whose nodes all have the
same feature `a`, a network that aggregates by means, or by maxima, gives one feature to all the nodes of
all the graphs. -/
theorem mean_max_unlabeled {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {H : ℕ → Type} {m : ℕ → Type}
    (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h₁ : ∀ v, ∃ u, G₁.Adj v u) (h₂ : ∀ v, ∃ u, G₂.Adj v u) (k : ℕ)
    (v₁ : V₁) (v₂ : V₂) :
    (meanGNN f φ).feature G₁ (fun _ => a) k v₁ = (meanGNN f φ).feature G₂ (fun _ => a) k v₂ ∧
      (maxGNN f φ).feature G₁ (fun _ => a) k v₁ = (maxGNN f φ).feature G₂ (fun _ => a) k v₂ :=
  Gin.mean_max_unlabeled f φ a h₁ h₂ k v₁ v₂

/-- **Section 5, less powerful than the test.** The Weisfeiler–Lehman test tells apart two graphs that
no network aggregating by means or by maxima tells apart, whatever its readout. The mean is over the
neighbors, or over the node and its neighbors, as in the graph convolutional network of Equation (2.3). -/
theorem mean_max_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V),
    (∀ {𝒳 : Type} (T : WLTest 𝒳) (a : 𝒳), ∃ k, T.DecidesAt k G₁ (fun _ => a) G₂ (fun _ => a)) ∧
    ∀ {H : ℕ → Type} {m : ℕ → Type} (f : ∀ k, H k → m k → ℝ)
      (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) (a : H 0) (K : ℕ),
      nodes ((meanGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((meanGNN f φ).feature G₂ (fun _ => a) K) ∧
      nodes ((maxGNN f φ).feature G₁ (fun _ => a) K) =
        nodes ((maxGNN f φ).feature G₂ (fun _ => a) K) ∧
      ∀ ψ : ∀ k, (m k → ℝ) → H (k + 1),
        nodes ((closedMeanGNN f ψ).feature G₁ (fun _ => a) K) =
          nodes ((closedMeanGNN f ψ).feature G₂ (fun _ => a) K) :=
  Gin.mean_max_less_powerful

/-- **Corollary 8**, corrected. On a countable `𝒳` there is `f` such that the means of `f` over two
nonempty multisets are equal if and only if the multisets have the same distribution. That is, for
`|X₁| ≤ |X₂|`, the multiplicities in `X₂` are those in `X₁` times a rational number `q ≥ 1`. The paper
says an integer. -/
theorem corollary8 {𝒳 : Type} [Countable 𝒳] {n : ℕ} (hn : 0 < n) :
    (∃ f : 𝒳 → Fin n → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₂ ≠ 0 →
      (meanPool f X₁ = meanPool f X₂ ↔ SameDistribution X₁ X₂)) ∧
    ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 → X₁.card ≤ X₂.card → (SameDistribution X₁ X₂ ↔
      ∃ q : ℚ, 1 ≤ q ∧ open Classical in ∀ x, (X₂.count x : ℚ) = q * X₁.count x) :=
  Gin.corollary8 hn

/-- **The integer of Corollary 8.** Two multisets can have the same distribution when neither is a
repetition of the other. -/
theorem corollary8_integer : ∃ X₁ X₂ : Multiset (Fin 2), X₁ ≠ 0 ∧ X₁.card ≤ X₂.card ∧
    SameDistribution X₁ X₂ ∧ ¬ ∃ k : ℕ, X₂ = k • X₁ :=
  Gin.corollary8_integer

/-- **Corollary 9.** On a countable `𝒳` there is `f`, with values in the sequences of real numbers, such
that the elementwise maxima of `f` over two nonempty multisets are equal if and only if the multisets
have the same underlying set. -/
theorem corollary9 {𝒳 : Type} [Countable 𝒳] : ∃ f : 𝒳 → ℕ → ℝ, ∀ X₁ X₂ : Multiset 𝒳, X₁ ≠ 0 →
    X₂ ≠ 0 → (maxPool f X₁ = maxPool f X₂ ↔ ∀ x, x ∈ X₁ ↔ x ∈ X₂) :=
  Gin.corollary9

/-- **Section 7, GIN-ε and GIN-0.** There are two graphs that a GIN with some `ε` and perceptrons with
two layers maps to different embeddings, and that no GIN with `ε = 0` tells apart, with any input
vectors, any functions in the place of the perceptrons and any readout of the multiset of the features. -/
theorem gin_zero_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V)
    (x₁ x₂ : V → Fin 2),
    (∃ (d : ℕ → ℕ) (ε : ℕ → ℝ) (mlp : ∀ k, (Fin (width 2 d k) → ℝ) → Fin (width 2 d (k + 1)) → ℝ)
      (K : ℕ), (∀ k, IsTwoLayerMLP (mlp k)) ∧
      ginEmbed ε mlp K G₁ (fun v => oneHot (x₁ v)) ≠ ginEmbed ε mlp K G₂ (fun v => oneHot (x₂ v))) ∧
    ∀ (d : ℕ → ℕ) (mlp : ∀ k, (Fin (d k) → ℝ) → Fin (d (k + 1)) → ℝ) (e : Fin 2 → Fin (d 0) → ℝ)
      (k : ℕ), nodes ((gin 0 mlp).feature G₁ (fun v => e (x₁ v)) k) =
        nodes ((gin 0 mlp).feature G₂ (fun v => e (x₂ v)) k) :=
  Gin.gin_zero_less_powerful

end LessPowerful

end GinChallenge
