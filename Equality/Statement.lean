module

public import Equality.Rigidity

/-! The equality assertion in *Two distances in a finite-dimensional normed space*.
The longer allowed distance is normalized to 1. -/

@[expose] public section

namespace TwoDistances

/-- The closed cube [-1,1]^d. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ 1}

/-- All d-tuples with entries in {0,1,2}. -/
def grid (d : ℕ) : Set (Fin d → ℝ) :=
  Set.range (fun u : Fin d → Fin 3 => fun i => ((u i).val : ℝ))

/-- Equality in the two-distance bound, including the converse. The set S is
arbitrary. By `arbitrary_set` the hypotheses make it finite, so `Set.ncard` is its
number of points. The same linear map T describes the unit ball and the grid. -/
theorem swanepoel_equality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (S : Set E)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x - y‖ = r ∨ ‖x - y‖ = 1) :
    S.ncard = 3 ^ d ↔
      r = 1 / 2 ∧ ∃ (a : E) (T : (Fin d → ℝ) ≃ₗ[ℝ] E),
        Metric.closedBall (0 : E) 1 = T '' cube d ∧
        S = (fun x => a + (1 / 2 : ℝ) • T x) '' grid d := by
  constructor
  · exact equality_forward hd hdim hr hr' S h
  · rintro ⟨_,a,T,_,hS⟩
    rw [hS]
    exact grid_image_card a T

end TwoDistances
