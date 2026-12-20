module

public import Equality.Grid

/-! Assemble the equality implication. The cardinality bound is used for finiteness
and to identify the ratio. All subsequent geometry needs only separation
by at least 1/2 and diameter at most 1. -/

open Set Metric

@[expose] public section

namespace TwoDistances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem equality_forward {d : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank ℝ E = d)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (S : Set E)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x - y‖ = r ∨ ‖x - y‖ = 1)
    (hc : S.ncard = 3 ^ d) :
    r = 1 / 2 ∧ ∃ (a : E) (T : (Fin d → ℝ) ≃ₗ[ℝ] E),
      closedBall (0 : E) 1 = T '' {x | ∀ i, |x i| ≤ 1} ∧
      S = (fun x => a + (1 / 2 : ℝ) • T x) ''
        range (fun u : Fin d → Fin 3 => fun i => ((u i).val : ℝ)) := by
  have h' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r ∨ dist x y = 1 := by
    simpa only [dist_eq_norm] using h
  have hf := (arbitrary_set S hr hr' h').1
  have hcard : S.ncard = 3 ^ Module.finrank ℝ E := hc.trans (by rw [hdim])
  have he := equality_ratio hf.toFinset hr hr'
    (fun x hx y hy => h' x (hf.mem_toFinset.mp hx) y (hf.mem_toFinset.mp hy))
    (by omega) (by rwa [← ncard_eq_toFinset_card S hf])
  have hratio : r = 1/2 := by linarith
  have P : Packed S := by
    apply packed_of_large S hf _ _ hcard.ge
    · intro x hx y hy
      by_cases hn : x = y
      · simp [hn]
      rcases h x hx y hy hn with e|e <;> linarith
    · intro x hx y hy hn
      rcases h x hx y hy hn with e|e <;> linarith
  obtain ⟨T,hT⟩ := P.parallelotope hdim
  obtain ⟨a,ha⟩ := P.grid_image hc.ge T hT
  refine ⟨hratio,a,T,?_,ha⟩
  ext x
  rw [mem_closedBall,dist_zero_right]
  constructor
  · exact fun hx => ⟨T.symm x,(hT _).mp (by rwa [T.apply_symm_apply]),T.apply_symm_apply _⟩
  · rintro ⟨u,hu,rfl⟩
    exact (hT _).mpr hu

end TwoDistances
