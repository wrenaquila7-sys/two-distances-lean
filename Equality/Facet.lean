module

public import Equality.Symmetry
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! A supporting hyperplane on which the ball has relative interior.
Choose a functional with a maximal set of tight constraints on S-S. -/

open Set Metric
open scoped Pointwise

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
local notation "L" => E →ₗ[ℝ] ℝ

/-- Projection along a onto the kernel. -/
noncomputable def kerProj (f : L) (a : E) (ha : f a = 1) : E →ₗ[ℝ] f.ker :=
  (LinearMap.id - f.smulRight a : E →ₗ[ℝ] E).codRestrict f.ker fun x => by
    rw [LinearMap.mem_ker]
    change f (x - f x • a) = 0
    simp [ha]

theorem kerProj_apply (f : L) (a : E) (ha : f a = 1) (x : E) :
    (kerProj f a ha x : E) = x - f x • a := rfl

@[simp] theorem kerProj_mem (f : L) (a : E) (ha : f a = 1) (x : f.ker) :
    kerProj f a ha x = x := by
  apply Subtype.ext
  rw [kerProj_apply,LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

def sectionAt (f : L) (a : E) : Set f.ker := {v | ‖a + (v:E)‖ ≤ 1}

theorem convex_sectionAt (f : L) (a : E) : Convex ℝ (sectionAt f a) := by
  have he : sectionAt f a = f.ker.subtype ⁻¹' closedBall (-a) 1 := by
    ext v
    change ‖a + (v:E)‖ ≤ 1 ↔ (v:E) ∈ closedBall (-a) 1
    rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,add_comm]
  rw [he]
  exact (convex_closedBall _ _).linear_preimage _

structure Facet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →ₗ[ℝ] ℝ
  a : E
  unit : ‖a‖ ≤ 1
  top : f a = 1
  bound : ∀ x : E, ‖x‖ ≤ 1 → f x ≤ 1
  full : (interior (sectionAt f a)).Nonempty

theorem Facet.dim [FiniteDimensional ℝ E] (F : Facet E) :
    1 + Module.finrank ℝ F.f.ker = Module.finrank ℝ E := by
  have hr : F.f.range = ⊤ := LinearMap.range_eq_top.mpr fun r =>
    ⟨r • F.a, by simp [F.top]⟩
  have h := F.f.finrank_range_add_finrank_ker
  rwa [hr,finrank_top,Module.finrank_self] at h

private theorem Packed.positive (P : Packed S) (g : L) (hg : g ≠ 0) :
    ∃ z ∈ S-S, 0 < g z := by
  by_contra! hn
  have aux (x : E) : g x ≤ 0 := by
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
    have h := P.bound g 0 hn hu
    rw [map_smul,smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h (inv_pos.mpr hp)
  apply hg
  ext x
  have h := aux (-x)
  rw [map_neg] at h
  exact le_antisymm (aux _) (neg_nonpos.mp h)

private theorem Packed.support (P : Packed S) :
    ∃ f : L, (∀ z ∈ S-S, f z ≤ 1) ∧
      ∀ g : L, (∀ z ∈ S-S, f z = 1 → g z = 0) → g = 0 := by
  let D := S-S
  let tight := fun f : L => {z ∈ D | f z = 1}
  let A := {T : Set E | ∃ f : L, (∀ z ∈ D, f z ≤ 1) ∧ T = tight f}
  have hD := P.finite.sub P.finite
  have hA : A.Finite := hD.powerset.subset (by
    rintro _ ⟨f,_,rfl⟩ z hz
    exact hz.1)
  have hne : A.Nonempty := ⟨_,0,fun z _ => by simp,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,hm⟩ := finite_max hA hne Set.ncard
  refine ⟨f,hf,fun g hg => ?_⟩
  by_contra h
  obtain ⟨t,_,hb,w,hw,he,hp⟩ := first_tie hD f g 1 hf
    (fun z hz e => (hg z hz e).le) (P.positive g h)
  have sub : tight f ⊆ tight (f + t • g) := by
    rintro z ⟨hz,ez⟩
    exact ⟨hz,by simp [ez,hg z hz ez]⟩
  have ss : tight f ⊂ tight (f + t • g) := (ssubset_iff_of_subset sub).mpr
    ⟨w,⟨hw,he⟩,fun h' => hp.ne' (hg w hw h'.2)⟩
  exact (ncard_lt_ncard ss (hD.sep _)).not_ge (hm _ ⟨_,hb,rfl⟩)

theorem Packed.facet [FiniteDimensional ℝ E] [Nontrivial E] (P : Packed S) :
    Nonempty (Facet E) := by
  obtain ⟨f,hf,ht⟩ := P.support
  have htight : ∃ a ∈ S-S, f a = 1 := by
    by_contra! h
    obtain ⟨g,hg,_⟩ := (⊥ : Submodule ℝ E).exists_le_ker_of_lt_top bot_lt_top
    exact hg (ht g (fun z hz e => (h z hz e).elim))
  obtain ⟨a,ha,he⟩ := htight
  have hu : ‖a‖ ≤ 1 := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp ha
    exact P.diam x hx y hy
  refine ⟨f,a,hu,he,fun x hx => P.bound f _ hf hx,?_⟩
  have h0 : (0 : f.ker) ∈ sectionAt f a := by simpa [sectionAt] using hu
  rw [(convex_sectionAt f a).interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ h0)]
  suffices h : Submodule.span ℝ (sectionAt f a) = ⊤ by
    rw [h,Submodule.toAffineSubspace_top]
  by_contra hn
  obtain ⟨l,hl,hker⟩ := (Submodule.span ℝ (sectionAt f a)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hn)
  have hg : l.comp (kerProj f a he) = 0 := by
    apply ht
    intro z hz e
    apply LinearMap.mem_ker.mp
    apply hker
    apply Submodule.subset_span
    change ‖a + (kerProj f a he z : E)‖ ≤ 1
    rw [kerProj_apply,e,one_smul,add_sub_cancel]
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    exact P.diam x hx y hy
  apply hl
  ext v
  simpa using DFunLike.congr_fun hg (v:E)

end TwoDistances
