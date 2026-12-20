module

public import Equality.Sweep

/-! Replacing an exposed difference by a better one for a given objective.
The two differences maximize a common functional at the instant of the tie. -/

open Set Filter Topology
open scoped Pointwise

@[expose] public section

namespace TwoDistances

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
local notation "L" => E →ₗ[ℝ] ℝ

def StrictMax (D : Set E) (f : L) (a : E) : Prop :=
  ∀ z ∈ D, z ≠ a → f z < f a

theorem StrictMax.le {D : Set E} {f : L} {a : E} (h : StrictMax D f a)
    (z : E) (hz : z ∈ D) : f z ≤ f a := by
  by_cases hza : z = a
  · exact (congrArg f hza).le
  exact (h z hz hza).le

/-- The old and new strict maximizers and their common supporting functional. -/
structure Transition (D : Set E) (f g : L) (t : ℝ) (a b : E) : Prop where
  pos : 0 < t
  old : StrictMax D f a
  tied : (f + t • g) b = (f + t • g) a
  top : ∀ z ∈ D, (f + t • g) z ≤ (f + t • g) a
  better : g a < g b
  new : ∃ l : L, StrictMax D l b
  par : ParallelTies D f g

theorem transition_exists {D : Set E} (hf : D.Finite) {a : E} (ha : a ∈ D)
    {k : L} (hk : StrictMax D k a) (g : L) (hgain : ∃ w ∈ D, g a < g w) :
    ∃ (f : L) (t : ℝ) (b : E), b ∈ D ∧ Transition D f g t a b := by
  obtain ⟨f,hi,hp,hm⟩ := generic_sweep hf g k a hk
  have ho : StrictMax D f a := hm
  let A := D - {a}
  have hA : A.Finite := hf.sub (finite_singleton a)
  have hbound (u : E) (hu : u ∈ A) : f u ≤ 0 := by
    obtain ⟨z,hz,_,rfl,rfl⟩ := mem_sub.mp hu
    rw [map_sub]
    exact sub_nonpos.mpr (ho.le _ hz)
  have hzero (u : E) (hu : u ∈ A) (e : f u = 0) : g u ≤ 0 := by
    obtain ⟨z,hz,_,rfl,rfl⟩ := mem_sub.mp hu
    rw [map_sub, sub_eq_zero] at e
    rw [hi hz ha e, sub_self, map_zero]
  obtain ⟨w,hw,hw'⟩ := hgain
  have hpos : ∃ u ∈ A, 0 < g u :=
    ⟨w-a,sub_mem_sub hw (mem_singleton a),by rwa [map_sub, sub_pos]⟩
  obtain ⟨t,ht,hub,u,hu,he,hgu⟩ := first_tie hA f g 0 hbound hzero hpos
  let h := f + t • g
  have htop (z : E) (hz : z ∈ D) : h z ≤ h a := by
    have hh : h (z-a) ≤ 0 := hub _ (sub_mem_sub hz (mem_singleton a))
    rwa [map_sub, sub_nonpos] at hh
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hu
  have hza : z = a := hz
  subst z
  change h (y-a) = 0 at he
  rw [map_sub, sub_eq_zero] at he
  rw [map_sub, sub_pos] at hgu
  let F := {z ∈ D | h z = h a}
  obtain ⟨b,⟨hb,heb⟩,hbmax⟩ := finite_max (hf.sep (fun z => h z = h a))
    (show F.Nonempty from ⟨y,hy,he⟩) g
  refine ⟨f,t,b,hb,ht,ho,heb,htop,hgu.trans_le (hbmax y ⟨hy,he⟩),?_,hp⟩
  have hpos' : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hs⟩ := (hpos'.and (small_tilt (hf.sub (finite_singleton b)) h g)).exists
  refine ⟨h + r • g,fun z hz hne => ?_⟩
  rcases (htop z hz).lt_or_eq with hlt|heq
  · have hv := hs (z-b) (sub_mem_sub hz (mem_singleton b)) (by rwa [map_sub,sub_neg,heb])
    rwa [map_sub, sub_neg] at hv
  · have hg : g z < g b := by
      apply (hbmax z ⟨hz,heq⟩).lt_of_ne
      intro e
      apply hne
      apply hi hz hb
      have hv : h z = h b := heq.trans heb.symm
      simpa only [h,LinearMap.add_apply,LinearMap.smul_apply,e,add_left_inj] using hv
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,heb,heq]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hg hr) _


theorem Transition.flip {S : Set E} {f g : L} {t : ℝ} {a b : E}
    (T : Transition (S-S) f g t a b) :
    Transition (S-S) (-f) (-g) t (-a) (-b) := by
  have negD (u : E) (hu : u ∈ S-S) : -u ∈ S-S := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
    rw [neg_sub]
    exact sub_mem_sub hy hx
  have negMax (l : L) (c : E) (hl : StrictMax (S-S) l c) : StrictMax (S-S) (-l) (-c) := by
    intro z hz hne
    have hh := hl (-z) (negD z hz) (by simpa [neg_eq_iff_eq_neg] using hne)
    simpa using hh
  have eq (r : ℝ) : -f + r • -g = -(f + r • g) := by rw [smul_neg, neg_add]
  refine ⟨T.pos,negMax f a T.old,?_,?_,?_,?_,?_⟩
  · simpa only [eq, LinearMap.neg_apply, map_neg, neg_neg] using T.tied
  · intro z hz
    rw [eq]
    simpa only [LinearMap.neg_apply,map_neg,neg_neg] using T.top (-z) (negD z hz)
  · simpa using T.better
  · obtain ⟨l,hl⟩ := T.new
    exact ⟨-l,negMax l b hl⟩
  · intro r u hu v hv h1 h2
    simp only [eq,LinearMap.neg_apply,neg_eq_zero] at h1 h2
    simpa only [LinearMap.neg_apply,neg_smul,neg_inj] using T.par r u hu v hv h1 h2

end TwoDistances
