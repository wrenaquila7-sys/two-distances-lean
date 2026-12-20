# Two distances in a finite-dimensional normed space

Wren Aquila, December 2026

This Lean 4 project formalises the cardinality bound in the paper
"Two distances in a finite-dimensional normed space" by Wren Aquila
([PDF and source](https://github.com/wrenaquila7-sys/papers)). In a real normed space of dimension `d`, a set with at
most two positive distances has at most `3^d` points. The project also gives
a sharp example and the necessary distance ratio at equality. The paper
proves the classification of the unit ball and of all extremal sets.

## Build

With [elan](https://github.com/leanprover/elan), git and curl installed, run the
following commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
```

The first command downloads precompiled Mathlib files to save build time.
The second builds both modules and their local dependencies. elan reads
`lean-toolchain` and Lake reads `lake-manifest.json` to select the versions
below. The build prints no warnings (it also passes `lake build --wfail`).

- Lean 4.36.0, toolchain `leanprover/lean4:v4.36.0`
- Mathlib v4.36.0, revision
  [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

## Results

All declarations below are in the `TwoDistances` namespace. For allowed
distances `0 < a <= b`, the normalised distances are `r = a/b` and `1`.
Either value may be absent.

| Declaration | Statement |
| --- | --- |
| [`separated`](TwoDistances.lean) | At most `(3 - r)^d` points for `0 < r < 1/2`. |
| [`dense`](TwoDistances.lean) | At most `(1 + 1/r)^d` points for `1/2 <= r <= 1`. |
| [`cardinality`](TwoDistances.lean) | At most `3^d` points in the normalised case. |
| [`swanepoel`](TwoDistances.lean) | The two-distance cardinality bound for finite sets with allowed distances `a` and `b`. |
| [`arbitrary_set`](Sharpness.lean) | Finiteness and the same bound for arbitrary sets. |
| [`equality_ratio`](Sharpness.lean) | In positive dimension, equality forces `b = 2*a`. |
| [`ternary_grid`](Sharpness.lean) | A set of `3^d` points in the maximum norm with allowed distances `1` and `2`. |

For the grid in the paper's normalisation, scale the example by `1/2`.
The volume argument in Lean uses open balls. With `t = (1 - r)/2`,
`mix t K` is the sum of `(1 - t) K` and `t (-K)`. For the thickened class
`K` this is the open-ball version of the paper's expanded set scaled by `r`.

## ConvexGeom

The Brunn-Minkowski inequality comes from Yegor Gorodzha's
[ConvexGeom](https://github.com/egor1729/lean-convex-geometry/tree/e1ffcc7c5d820d73428d5f14b228270b8cae0e6a),
revision `e1ffcc7c5d820d73428d5f14b228270b8cae0e6a`.
The two required modules, [Measure](ConvexGeom/Util/Measure.lean) and
[BrunnMinkowski](ConvexGeom/Volume/BrunnMinkowski.lean), are included
unchanged under the [Apache License 2.0](ConvexGeom/LICENSE).

## Licence

`TwoDistances.lean` and `Sharpness.lean` are by Wren Aquila and are released
under the Apache License 2.0 ([LICENSE](LICENSE)). The files in `ConvexGeom/`
are by Yegor Gorodzha, also under the Apache License 2.0
([ConvexGeom/LICENSE](ConvexGeom/LICENSE)).
