# Hornik, Stinchcombe, White: exact representation on finite sets

## Source

K. Hornik, M. Stinchcombe, H. White, *Multilayer feedforward networks are universal approximators*,
Neural Networks 2 (1989), 359-366, <https://doi.org/10.1016/0893-6080(89)90020-8>, Theorem 2.5.

## Statement

- `External.Hornik1989.IsSquashing`: Definition 2.3, a squashing function.
- `External.Hornik1989.theorem2_5`: for a squashing function `Ψ` that achieves `0` and `1`, a network with
  one hidden layer and one hidden unit for each point takes any given values at finitely many points of
  `ℝ^r`. The output is in `ℝ^s`, as in the remark after the theorem.

## Proof

The source's. Its first step treats points of the real line in increasing order: each hidden unit goes from
`0` to `1` between two consecutive points (`step1`). Its second step finds a vector `p` for which the
products `p · x` are distinct at the given points, since the vectors to avoid are in a finite union of
hyperplanes (`step2`).

## Use in the paper

Section 4.1 of the paper models the functions `f` and `φ` of Corollary 6 by multi-layer perceptrons,
"thanks to the universal approximation theorem (Hornik et al., 1989; Hornik, 1991)". The density theorems
of these two works give an approximation of a continuous function on a compact set, and the paper needs
functions that keep multisets apart. Theorem 2.5 of the first work gives them on finite sets, which are the
sets that occur for graphs with bounded degrees. The rectified linear unit is not a squashing function, and the
difference `ReLU(t) - ReLU(t - 1)` of two of them is one (`Gin.isSquashing_ramp`), which gives
`Gin.exists_isTwoLayerMLP_eqOn`.
