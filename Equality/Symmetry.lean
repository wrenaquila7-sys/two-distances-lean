module

public import Equality.Contact

/-! A center for the saturated packing, without any equality assumption
on Brunn–Minkowski other than the two inclusions proved in Packing. -/

open Set Metric
open scoped Pointwise

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
local notation "L" => E →ₗ[ℝ] ℝ

/-- Fix the sum of the endpoints once. Every linear objective attains
its width at a pair with that same sum. -/
theorem Packed.width (P : Packed S) :
    ∃ c : E, ∀ g : L, ∃ x ∈ S, ∃ y ∈ S, x+y = c ∧ ∀ z ∈ S-S, g z ≤ g (x-y) := by
  have hf := P.finite.sub P.finite
  obtain ⟨z,hz⟩ := P.nonempty
  obtain ⟨k,hk⟩ := linear_injective_on hf
  obtain ⟨a,ha,hmax⟩ := finite_max hf ⟨z-z,sub_mem_sub hz hz⟩ k
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp ha
  let c := p + q
  let A := {u ∈ S-S | (∃ x ∈ S, ∃ y ∈ S, x+y = c ∧ x-y = u) ∧
    ∃ l : L, StrictMax (S-S) l u}
  have hA : A.Nonempty := by
    refine ⟨p-q,sub_mem_sub hp hq,⟨p,hp,q,hq,rfl,rfl⟩,k,fun v hv hne => ?_⟩
    exact (hmax v hv).lt_of_ne fun e => hne (hk hv (sub_mem_sub hp hq) e)
  refine ⟨c,fun g => ?_⟩
  obtain ⟨_,⟨ha,⟨x,hx,y,hy,he,rfl⟩,l,hl⟩,hm⟩ := finite_max (hf.subset (show A ⊆ S-S from
    fun _ h => h.1)) hA g
  refine ⟨x,hx,y,hy,he,fun w hw => ?_⟩
  by_contra! h
  obtain ⟨f,t,b,hb,T⟩ := transition_exists hf ha hl g ⟨w,hw,h⟩
  obtain ⟨x',hx',y',hy',rfl⟩ := mem_sub.mp hb
  have eq := P.same_sum hx hy hx' hy' T
  exact T.better.not_ge (hm _ ⟨sub_mem_sub hx' hy',⟨x',hx',y',hy',eq.symm.trans he,rfl⟩,T.new⟩)

/-- The geometry after centering. Each tile center is 4(x-c) in units
of a quarter-ball. It belongs to 2B, and the tiles cover 3B. -/
structure Centered (S : Set E) (c : E) : Prop where
  small : ∀ x ∈ S, ‖(2:ℝ) • (x-c)‖ ≤ 1
  triple : ∀ z : E, ‖z‖ ≤ 1 → ∃ x ∈ S, ‖(3:ℝ) • z - (4:ℝ) • (x-c)‖ ≤ 1

theorem Packed.central (P : Packed S) :
    ∃ c : E, (∀ x ∈ S, ‖(2:ℝ) • (x-c)‖ ≤ 1) ∧
      ∀ z : E, ‖z‖ ≤ 1 → c + (1/2:ℝ) • z ∈ convexHull ℝ S := by
  obtain ⟨a,ha⟩ := P.width
  refine ⟨(1/2:ℝ) • a,?_,?_⟩
  · intro u hu
    rw [← dist_zero_right, ← mem_closedBall]
    by_contra hn
    obtain ⟨f,b,hb,ht⟩ := geometric_hahn_banach_closed_point (convex_closedBall _ _)
      isClosed_closedBall hn
    obtain ⟨x,hx,y,hy,he,hm⟩ := ha f.toLinearMap
    have hu' : f (u-y) ≤ f (x-y) := hm _ (sub_mem_sub hu hy)
    have hf := hb (x-y) (by rw [mem_closedBall,dist_zero_right]; exact P.diam _ hx _ hy)
    rw [← he] at ht
    simp only [map_smul,map_add,map_sub,smul_eq_mul] at ht hf hu'
    linarith
  · intro z hz
    by_contra hn
    obtain ⟨f,b,hb,ht⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
      (P.finite.isCompact_convexHull ℝ).isClosed hn
    obtain ⟨x,hx,y,hy,he,hm⟩ := ha f.toLinearMap
    have hz' : f z ≤ f (x-y) := P.bound f.toLinearMap _ hm hz
    have hf := hb _ (subset_convexHull ℝ S hx)
    rw [← he] at ht
    simp only [map_smul,map_add,map_sub,smul_eq_mul] at ht hz'
    linarith

theorem Packed.centered (P : Packed S) : ∃ c, Centered S c := by
  obtain ⟨c,hc,hp⟩ := P.central
  refine ⟨c,hc,fun z hz => ?_⟩
  obtain ⟨x,hx,hu⟩ := P.cover _ (hp z hz) z hz
  refine ⟨x,hx,?_⟩
  rwa [show (3:ℝ) • z - (4:ℝ) • (x-c) =
    (4:ℝ) • (c + (1/2:ℝ) • z - x) + z by module]

end TwoDistances
