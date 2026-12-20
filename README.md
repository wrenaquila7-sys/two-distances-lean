# Two distances in a finite-dimensional normed space

Wren Aquila, December 2026

This Lean 4 project accompanies the paper
"Two distances in a finite-dimensional normed space" by Wren Aquila
([PDF and source](https://github.com/wrenaquila7-sys/papers)). It formalises
the cardinality bound and the characterisation of equality.

Let `X` be a real normed space of dimension `d >= 1`. A subset of `X` with at
most two positive distances has at most `3^d` points. Suppose that any two
distinct points of a subset `S` are at distance `r` or `1`, where `0 < r <= 1`.
Then `S` has exactly `3^d` points if and only if `r = 1/2` and there are a point
`a` of `X` and an invertible linear map `T` from `R^d` to `X` such that the
closed unit ball is `T([-1,1]^d)` and `S = a + (1/2) T({0,1,2}^d)`.

## Build

With [elan](https://github.com/leanprover/elan), git and curl installed, run the
following commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
```

The first command downloads precompiled Mathlib files to save build time.
The second builds all modules of the project. elan reads
`lean-toolchain` and Lake reads `lake-manifest.json` to select the versions
below. The build prints no warnings (it also passes `lake build --wfail`).

- Lean 4.36.0, toolchain `leanprover/lean4:v4.36.0`
- Mathlib v4.36.0, revision
  [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

## Results

All declarations below are in the `TwoDistances` namespace.

### The cardinality bound

For allowed distances `0 < a <= b`, the normalised distances are `r = a/b`
and `1`. Either value may be absent.

| Declaration | Statement |
| --- | --- |
| [`separated`](TwoDistances.lean) | At most `(3 - r)^d` points for a finite set and `0 < r < 1/2`. |
| [`dense`](TwoDistances.lean) | At most `(1 + 1/r)^d` points for a finite set and `1/2 <= r <= 1`. |
| [`cardinality`](TwoDistances.lean) | At most `3^d` points in the normalised case. |
| [`swanepoel`](TwoDistances.lean) | The two-distance cardinality bound for finite sets with allowed distances `a` and `b`. |
| [`arbitrary_set`](Sharpness.lean) | Finiteness and the same bound for arbitrary sets. |
| [`equality_ratio`](Sharpness.lean) | In positive dimension, equality forces `b = 2*a`. |
| [`ternary_grid`](Sharpness.lean) | A set of `3^d` points in the maximum norm with allowed distances `1` and `2`. |

For the grid in the paper's normalisation, scale the example by `1/2`.
The volume argument in Lean uses open balls. With `t = (1 - r)/2`,
`mix t K` is the sum of `(1 - t) K` and `t (-K)`. For the thickened class
`K` this is the open-ball version of the paper's expanded set scaled by `r`.

### Equality

| Declaration | Statement |
| --- | --- |
| [`swanepoel_equality`](Equality/Statement.lean) | The characterisation of equality stated above, in both directions. |
| [`tiling_lemma`](Equality/Tiling.lean) | If finitely many translates of a compact convex body `K` with nonempty interior tile `3K`, then `K` is a parallelotope. |
| [`brunn_minkowski_equality`](Equality/BMEquality.lean) | If a compact convex body `K` with nonempty interior satisfies `vol(K - K) = 2^d vol(K)`, then `K` is centrally symmetric. |

In `swanepoel_equality` the norm and the set `S` are arbitrary. The longer
distance is `1`, as in the paper's theorem. The number of points is `Set.ncard S`,
and `S` is finite by `arbitrary_set`. `cube d` is `[-1,1]^d` and `grid d` is
`{0,1,2}^d`, both as sets of real functions on `Fin d`.

The formal proof of `swanepoel_equality` differs from the proof in the paper.
For a set `S` of `3^d` points, the Brunn-Minkowski inequality shows that the
closed balls of radius `1/4` about `S` cover the neighbourhood of radius `1/4`
of the convex hull of `S`, and that the unit ball is the convex hull of `S - S`.
As a linear functional varies, the two end points of a maximal difference move
by opposite vectors, so the convex hull of `S` is a translate of half the unit
ball. The points of `S` at which the functional of a facet is largest form an
extremal set one dimension lower. Induction on the dimension splits off the
coordinates of the maximum norm one at a time. Cutting each coordinate into
three intervals then identifies the grid.

This proof does not use the last two declarations in the table. They state the
two facts that the paper uses for the equality case, Lemma 1 and the second part
of Lemma 2, and their proofs here also differ from those in the paper.

## Replay

The tools below are part of the Lean toolchain. After the build, the first
command writes the theorem with everything it depends on to a file of about
270 MB. The second replays that file in the Lean kernel from an empty environment.

```sh
lake env leanexport Equality.Statement -- TwoDistances.swanepoel_equality > equality.export
lake env leanchecker --from-export equality.export
```

The axioms used by a declaration can be printed with

```sh
printf 'import Equality.Statement\n#print axioms TwoDistances.swanepoel_equality\n' > Axioms.lean
lake env lean Axioms.lean
```

This prints `propext`, `Classical.choice` and `Quot.sound`, the three standard
axioms of Lean. The same commands apply to the other declarations with the
module that contains them.

## ConvexGeom

The Brunn-Minkowski inequality comes from Yegor Gorodzha's
[ConvexGeom](https://github.com/egor1729/lean-convex-geometry/tree/e1ffcc7c5d820d73428d5f14b228270b8cae0e6a),
revision `e1ffcc7c5d820d73428d5f14b228270b8cae0e6a`.
The two required modules, [Measure](ConvexGeom/Util/Measure.lean) and
[BrunnMinkowski](ConvexGeom/Volume/BrunnMinkowski.lean), are included
unchanged under the [Apache License 2.0](ConvexGeom/LICENSE).

## Licence

`TwoDistances.lean`, `Sharpness.lean` and the files in `Equality/` are by
Wren Aquila and are released under the Apache License 2.0 ([LICENSE](LICENSE)).
The files in `ConvexGeom/` are by Yegor Gorodzha, also under the Apache
License 2.0 ([ConvexGeom/LICENSE](ConvexGeom/LICENSE)).
