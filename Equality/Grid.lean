module

public import Equality.Box

/-! Uniqueness of the grid. Partition each [-1,1] coordinate into
three intervals of length less than 1. At equality all words occur.
In any row the three entries must be -1, 0, 1. -/

open Set

@[expose] public section

namespace TwoDistances

private noncomputable def bin (x : ℝ) : Fin 3 :=
  if x < -1/3 then 0 else if x < 1/3 then 1 else 2

private theorem bin_close {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : bin x = bin y) :
    |x-y| < 1 := by
  rw [abs_le] at hx hy
  rw [abs_lt]
  unfold bin at h
  split_ifs at h <;> first | contradiction | constructor <;> linarith

private theorem bin_order {x y : ℝ} (h : bin x < bin y) : x < y := by
  unfold bin at h
  split_ifs at h <;> first | omega | linarith

private theorem row (a : Fin 3 → ℝ) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, bin (a k) = k)
    (hs : ∀ k l, k ≠ l → 1 ≤ |a l - a k|) (k : Fin 3) :
    a k = (k.val : ℝ) - 1 := by
  have gap (i j : Fin 3) (lt : i < j) : 1 ≤ a j - a i := by
    have h : a i < a j := bin_order (by rwa [hb,hb])
    simpa only [abs_of_pos (sub_pos.mpr h)] using hs i j lt.ne
  have h1 := gap 0 1 (by decide)
  have h2 := gap 1 2 (by decide)
  have h0 := (abs_le.mp (ha 0)).1
  have h3 := (abs_le.mp (ha 2)).2
  fin_cases k <;> norm_num <;> linarith

/-- Recover the word of each point from its coordinates. -/
theorem ternary_coordinates {α : Type*} {S : Set α} (hf : S.Finite) {d : ℕ}
    (hc : 3 ^ d ≤ S.ncard) (q : α → Fin d → ℝ)
    (hb : ∀ x ∈ S, ∀ i, |q x i| ≤ 1)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, 1 ≤ |q x i - q y i|) :
    ∃ p : (Fin d → Fin 3) → α, range p = S ∧
      ∀ u i, q (p u) i = ((u i).val : ℝ) - 1 := by
  let code := fun x : α => fun i => bin (q x i)
  have hi : InjOn code S := by
    intro x hx y hy h
    by_contra hne
    obtain ⟨i,hsep⟩ := hs x hx y hy hne
    exact hsep.not_gt (bin_close (hb x hx i) (hb y hy i) (congrFun h i))
  have he : code '' S = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [(ncard_image_iff hf).mpr hi,ncard_univ,Nat.card_fun,Nat.card_fin,Nat.card_fin]
    exact hc
  have sur (u : Fin d → Fin 3) : ∃ x ∈ S, code x = u := by
    change u ∈ code '' S
    rw [he]
    exact mem_univ _
  choose p hp heq using sur
  refine ⟨p,?_,fun u i => ?_⟩
  · ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact hp u
    · intro hx
      exact ⟨code x,hi (hp _) hx (heq _)⟩
  · let w := fun k => Function.update u i k
    let a := fun k => q (p (w k)) i
    have hcode (k : Fin 3) : bin (a k) = k := by
      change code (p (w k)) i = k
      simp [heq,w]
    have hsep (k l : Fin 3) (hne : k ≠ l) : 1 ≤ |a l - a k| := by
      have hn : p (w l) ≠ p (w k) := by
        intro h
        have e := congrArg code h
        rw [heq,heq] at e
        exact hne (by simpa [w] using congrFun e.symm i)
      obtain ⟨j,hj⟩ := hs _ (hp _) _ (hp _) hn
      by_cases hji : j = i
      · subst j
        exact hj
      have e : code (p (w l)) j = code (p (w k)) j := by
        simp [heq,w,hji]
      exact (hj.not_gt (bin_close (hb _ (hp _) _) (hb _ (hp _) _) e)).elim
    simpa only [a,w,Function.update_eq_self] using
      row a (fun k => hb _ (hp (w k)) i) hcode hsep (u i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {d : ℕ}

theorem Packed.grid_image (P : Packed S) (hc : 3 ^ d ≤ S.ncard)
    (T : (Fin d → ℝ) ≃ₗ[ℝ] E) (hT : ∀ u, ‖T u‖ ≤ 1 ↔ ∀ i, |u i| ≤ 1) :
    ∃ a : E, S = (fun x => a + (1/2:ℝ) • T x) ''
      Set.range (fun u : Fin d → Fin 3 => fun i => ((u i).val : ℝ)) := by
  obtain ⟨c,C⟩ := P.centered
  let q := fun x => T.symm ((2:ℝ) • (x-c))
  have hq (x : E) : T (q x) = (2:ℝ) • (x-c) := T.apply_symm_apply _
  have hb (x : E) (hx : x ∈ S) : ∀ i, |q x i| ≤ 1 :=
    (hT _).mp (by rw [hq]; exact C.small x hx)
  have hs (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (hn : x ≠ y) :
      ∃ i, 1 ≤ |q x i - q y i| := by
    by_contra! h
    have ht : ‖q x - q y‖ < 1 :=
      (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).mpr fun i => by
        rw [Pi.sub_apply,Real.norm_eq_abs]
        exact h i
    rw [← norm_of_cube T hT,map_sub,hq,hq,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_of_nonneg (by norm_num)] at ht
    linarith [P.sep _ hx _ hy hn]
  obtain ⟨p,hp,he⟩ := ternary_coordinates P.finite hc q hb hs
  let a := c - (1/2:ℝ) • T (fun _ => 1)
  let b := fun u : Fin d → Fin 3 => fun i => ((u i).val : ℝ)
  refine ⟨a,?_⟩
  rw [← hp,← Set.range_comp]
  congr 1
  funext u
  have h : q (p u) = b u - (fun _ => 1) := funext (he u)
  have ht := hq (p u)
  rw [h,map_sub] at ht
  change p u = c - (1/2:ℝ) • T (fun _ => 1) + (1/2:ℝ) • T (b u)
  calc
    _ = c + (1/2:ℝ) • ((2:ℝ) • (p u - c)) := by module
    _ = _ := by rw [← ht]; module

theorem grid_image_card (a : E) (T : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    ((fun x => a + (1/2:ℝ) • T x) ''
      Set.range (fun u : Fin d → Fin 3 => fun i => ((u i).val : ℝ))).ncard = 3 ^ d := by
  rw [← Set.range_comp, Set.ncard_range_of_injective, Nat.card_fun,Nat.card_fin,Nat.card_fin]
  intro u v e
  have h := T.injective (smul_right_injective E (by norm_num : (1/2:ℝ) ≠ 0) (add_left_cancel e))
  funext i
  have hh : ((u i).val : ℝ) = (v i).val := congrFun h i
  exact Fin.ext (by exact_mod_cast hh)

end TwoDistances
