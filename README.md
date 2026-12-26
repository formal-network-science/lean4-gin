# GIN (Xu, Hu, Leskovec, Jegelka 2019), in Lean

A Lean 4 formalization, in progress, of Xu, Hu, Leskovec, Jegelka (2019), "How Powerful are Graph Neural Networks?", <https://arxiv.org/abs/1810.00826>.

This paper belongs to the hub [lean4-netsci-representation-learning](https://github.com/formal-network-science/lean4-netsci-representation-learning) (Representation learning), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
