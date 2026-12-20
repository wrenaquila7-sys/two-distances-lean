module

public import TwoDistances
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Corollaries of the two-distance bound

There is no finiteness assumption on the set in 'arbitrary_set'.
In positive dimension attaining the upper bound forces the long distance to be twice
the short one. The grid is a sharp example. The classification of extremal spaces
by the finite tiling theorem is separate.
-/

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem arbitrary_set (s : Set E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = a ∨ dist x y = b) :
    s.Finite ∧ s.ncard ≤ 3 ^ Module.finrank ℝ E := by
  have ht (t : Finset E) (hs : ↑t ⊆ s) : t.card ≤ 3 ^ Module.finrank ℝ E :=
    swanepoel t ha hab (fun x hx y hy => h x (hs hx) y (hs hy))
  have hf : s.Finite := by
    by_contra hn
    obtain ⟨t,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn (3 ^ Module.finrank ℝ E + 1)
    have := ht t hs
    rw [hc] at this
    exact Nat.not_succ_le_self _ this
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hf]
  exact ht hf.toFinset (by simp)

theorem equality_ratio (s : Finset E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = a ∨ dist x y = b)
    (hd : Module.finrank ℝ E ≠ 0) (he : s.card = 3 ^ Module.finrank ℝ E) :
    b = 2*a := by
  classical
  have hb := ha.trans_le hab
  let f : E → E := fun x => b⁻¹ • x
  have hin : Function.Injective f := by
    intro x y hxy
    have hc := congrArg (fun z : E => b • z) hxy
    simpa [f, smul_smul, hb.ne'] using hc
  have hc : ((s.image f).card : ℝ) = 3 ^ Module.finrank ℝ E := by
    rw [Finset.card_image_of_injective s hin, he]
    simp
  have h' : ∀ x ∈ s.image f, ∀ y ∈ s.image f, x ≠ y → dist x y = a/b ∨ dist x y = 1 := by
    intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    change dist (b⁻¹ • u) (b⁻¹ • v) = a / b ∨ dist (b⁻¹ • u) (b⁻¹ • v) = 1
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le,
      ← dist_eq_norm]
    rcases h u hu v hv (fun heq => hne (congrArg f heq)) with hh|hh
    · left
      rw [hh, div_eq_mul_inv, mul_comm]
    · right
      rw [hh, inv_mul_cancel₀ hb.ne']
  have hp := div_pos ha hb
  have hle := (div_le_one hb).mpr hab
  rcases lt_trichotomy (a/b) (1/2) with hlt|heq|hgt
  · have hl := separated _ hp hlt h'
    rw [hc] at hl
    exact False.elim ((pow_lt_pow_left₀ (by linarith : 3-a/b < 3) (by linarith) hd).not_ge hl)
  · have := (div_eq_iff hb.ne').mp heq
    linarith
  · have hl := dense _ hgt.le hle h'
    rw [hc] at hl
    have hu : (1:ℝ)/(a/b) < 2 := (div_lt_iff₀ hp).mpr (by linarith)
    exact False.elim ((pow_lt_pow_left₀ (by linarith : 1+1/(a/b) < 3) (by positivity) hd).not_ge hl)

theorem ternary_grid (d : ℕ) :
    ∃ s : Finset (Fin d → ℝ), s.card = 3^d ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1 ∨ dist x y = 2 := by
  classical
  let f : (Fin d → Fin 3) → (Fin d → ℝ) := fun u i => (u i).val
  have hin : Function.Injective f := by
    intro u v huv
    funext i
    have hh : ((u i).val : ℝ) = (v i).val := congrFun huv i
    exact Fin.ext (by exact_mod_cast hh)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hin]
    simp
  intro x hx y hy hne
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  have hd (i : Fin d) :
      dist (f u i) (f v i) = 0 ∨ dist (f u i) (f v i) = 1 ∨ dist (f u i) (f v i) = 2 := by
    simp only [f,Real.dist_eq]
    generalize u i = a
    generalize v i = b
    fin_cases a <;> fin_cases b <;> norm_num
  by_cases ht : ∃ i, dist (f u i) (f v i) = 2
  · right
    refine (dist_pi_eq_iff (by norm_num : (0:ℝ)<2)).mpr ⟨ht,fun i => ?_⟩
    rcases hd i with h0|h1|h2 <;> linarith
  · left
    refine (dist_pi_eq_iff (by norm_num : (0:ℝ)<1)).mpr ⟨?_,fun i => ?_⟩
    · by_contra h
      apply hne
      funext i
      rcases hd i with h0|h1|h2
      · exact dist_eq_zero.mp h0
      · exact False.elim (h ⟨i,h1⟩)
      · exact False.elim (ht ⟨i,h2⟩)
    · rcases hd i with h0|h1|h2
      · linarith
      · exact h1.le
      · exact False.elim (ht ⟨i,h2⟩)

end TwoDistances
