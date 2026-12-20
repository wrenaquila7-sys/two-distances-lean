module

public import Equality.Packing
public import Mathlib.Algebra.Module.Submodule.Union

/-! Elementary facts about moving linear functionals on finite sets.
A generic starting functional ensures that all the simultaneous ties in a
one-parameter family are parallel. -/

open Set Filter Topology
open scoped Pointwise

@[expose] public section

namespace TwoDistances

theorem finite_max {α β : Type*} [LinearOrder β] {A : Set α} (hf : A.Finite)
    (hne : A.Nonempty) (f : α → β) : ∃ a ∈ A, ∀ b ∈ A, f b ≤ f a := by
  simpa only [hf.mem_toFinset] using
    hf.toFinset.exists_max_image f (hf.toFinset_nonempty.mpr hne)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
local notation "L" => E →ₗ[ℝ] ℝ

/-- Move until the first new constraint becomes tight. -/
theorem first_tie {A : Set E} (hf : A.Finite) (f g : L) (b : ℝ)
    (hb : ∀ a ∈ A, f a ≤ b) (ht : ∀ a ∈ A, f a = b → g a ≤ 0)
    (hp : ∃ a ∈ A, 0 < g a) :
    ∃ t : ℝ, 0 < t ∧ (∀ a ∈ A, (f + t • g) a ≤ b) ∧
      ∃ a ∈ A, (f + t • g) a = b ∧ 0 < g a := by
  let C := {a ∈ A | 0 < g a}
  let r := fun a => (b - f a) / g a
  have hC : C.Nonempty := by simpa [C, Set.Nonempty] using hp
  obtain ⟨x,⟨hx,hgx⟩,hm⟩ := finite_max (hf.sep (fun a => 0 < g a)) hC (fun a => -r a)
  have hfx : f x < b := (hb x hx).lt_of_ne fun e => hgx.not_ge (ht x hx e)
  have hr : 0 < r x := div_pos (sub_pos.mpr hfx) hgx
  refine ⟨r x,hr,?_,x,hx,?_,hgx⟩
  · intro y hy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hg : 0 < g y
    · have hle : r x ≤ (b - f y) / g y := neg_le_neg_iff.mp (hm y ⟨hy,hg⟩)
      linarith [(le_div_iff₀ hg).mp hle]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hg), hb y hy]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, r,
      div_mul_cancel₀ _ hgx.ne', add_sub_cancel]

/-- Strict inequalities on a finite set survive a sufficiently small tilt. -/
theorem small_tilt {A : Set E} (hf : A.Finite) (f g : L) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ A, f a < 0 → (f + t • g) a < 0 := by
  refine hf.eventually_all.mpr fun a _ => ?_
  by_cases h : f a < 0
  · have hc : ContinuousAt (fun t : ℝ => f a + t * g a) 0 := by fun_prop
    have he := hc.eventually_lt (continuousAt_const (y:=(0:ℝ))) (by simpa using h)
    exact eventually_nhdsWithin_of_eventually_nhds (he.mono (fun _ h' _ => h'))
  · exact Eventually.of_forall fun _ h' => (h h').elim

theorem linear_injective_on {A : Set E} (hf : A.Finite) :
    ∃ f : L, InjOn f A := by
  let Z := (A - A) \ {0}
  have hZ : Z.Finite := (hf.sub hf).sdiff
  let _ := hZ.to_subtype
  obtain ⟨f,hin⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℝ)
    (fun x : Z => x.val) (fun x => x.property.2)
  refine ⟨f,fun x hx y hy h => ?_⟩
  by_contra hne
  exact hin ⟨x-y,sub_mem_sub hx hy,sub_ne_zero.mpr hne⟩ (by
    change f (x-y) = 0
    rw [map_sub, h, sub_self])

/-- We may preserve any specified strict maximum and be injective on
an auxiliary finite set at the same time. -/
theorem generic_tilt {A B : Set E} (ha : A.Finite) (hb : B.Finite)
    (k : L) (x : E) (hx : ∀ z ∈ A, z ≠ x → k z < k x) :
    ∃ f : L, InjOn f B ∧ ∀ z ∈ A, z ≠ x → f z < f x := by
  obtain ⟨p,hp⟩ := linear_injective_on hb
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, InjOn (⇑(k + t • p)) B := by
    suffices hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ B, ∀ v ∈ B,
        u ≠ v → (k + t • p) u ≠ (k + t • p) v by
      exact hh.mono fun _ h u hu v hv e => by_contra fun hne => h u hu v hv hne e
    refine hb.eventually_all.mpr fun u hu => hb.eventually_all.mpr fun v hv => ?_
    by_cases hn : u = v
    · exact Eventually.of_forall fun _ h => (h hn).elim
    by_cases hk : k u = k v
    · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      refine hpos.mono fun t ht _ => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hk, ne_eq,
        add_right_inj, mul_right_inj' ht.ne']
      exact fun e => hn (hp hu hv e)
    · have hc : ContinuousAt (fun t : ℝ => k u - k v + t * (p u - p v)) 0 := by fun_prop
      have hne := hc.eventually_ne (y:=0) (by simpa using sub_ne_zero.mpr hk)
      refine eventually_nhdsWithin_of_eventually_nhds (hne.mono fun t ht _ e => ht ?_)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e
      linarith
  obtain ⟨t,ht,h⟩ := (he.and (small_tilt (ha.sub (finite_singleton x)) k p)).exists
  refine ⟨k + t • p,ht,fun z hz hn => ?_⟩
  have hh := h (z-x) (sub_mem_sub hz (mem_singleton x)) (by rw [map_sub]; exact sub_neg.mpr (hx z hz hn))
  rwa [map_sub, sub_neg] at hh

/-- All differences tied by any member of the family lie on one line.
The two vector arguments may be zero. -/
def ParallelTies (D : Set E) (f g : L) : Prop :=
  ∀ t : ℝ, ∀ u ∈ D, ∀ v ∈ D, (f + t • g) u = 0 → (f + t • g) v = 0 →
    g u • v = g v • u

theorem generic_sweep {D : Set E} (hf : D.Finite) (g k : L) (x : E)
    (hx : ∀ z ∈ D, z ≠ x → k z < k x) :
    ∃ f : L, InjOn f D ∧ ParallelTies D f g ∧ ∀ z ∈ D, z ≠ x → f z < f x := by
  let q := fun v : E => (g v)⁻¹ • v
  obtain ⟨f,hi,hm⟩ := generic_tilt hf ((hf.union (hf.image q)).insert (0:E)) k x hx
  have hiD : InjOn f D := hi.mono (fun _ hv => Or.inr (Or.inl hv))
  refine ⟨f,hiD,?_,hm⟩
  intro t u hu v hv eu ev
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at eu ev
  have aux (z : E) (hz : z ∈ D) (ez : f z + t * g z = 0) (hg : g z = 0) : z = 0 := by
    apply hi (Or.inr (Or.inl hz)) (mem_insert _ _)
    rw [map_zero]
    rw [hg, mul_zero, add_zero] at ez
    exact ez
  by_cases hgu : g u = 0
  · rw [hgu, aux u hu eu hgu, zero_smul, smul_zero]
  by_cases hgv : g v = 0
  · rw [hgv, aux v hv ev hgv, zero_smul, smul_zero]
  have eq : q u = q v := by
    apply hi (Or.inr (Or.inr (mem_image_of_mem q hu))) (Or.inr (Or.inr (mem_image_of_mem q hv)))
    simp only [q, map_smul, smul_eq_mul]
    rw [show f u = -(t * g u) by linarith, show f v = -(t * g v) by linarith]
    field_simp
  have hz := congrArg (fun a : E => (g u * g v) • a) eq
  dsimp only [q] at hz
  rw [smul_smul, smul_smul, mul_inv_cancel_right₀ hgv, mul_comm (g u) (g v),
    mul_inv_cancel_right₀ hgu] at hz
  exact hz.symm

end TwoDistances
