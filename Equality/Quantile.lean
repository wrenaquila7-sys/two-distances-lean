module

public import Sharpness

/-! A calculus-free substitute for differentiation of two quantiles.
On an equally spaced partition, one increment of a is bounded by the
next increment of b. Summing leaves just one uncovered interval. -/

open Set

@[expose] public section

namespace TwoDistances.BM

/-- An increasing parameterization that takes every intermediate value. -/
structure Scale (R : ℝ) (a : ℝ → ℝ) : Prop where
  mono : MonotoneOn a (Icc 0 R)
  fill : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, ∀ t ∈ Icc (a x) (a y), ∃ v ∈ Icc 0 R, a v = t

variable {R : ℝ} {a b : ℝ → ℝ}

private theorem sum_steps (h : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, ∀ z ∈ Icc 0 R,
    x+z = 2*y → a y + b y ≤ a x + b z) (s : ℝ) (hs : 0 ≤ s) (n : ℕ)
    (hn : (n+1:ℝ)*s ≤ R) : a (n*s) - a 0 ≤ b ((n+1:ℝ)*s) - b s := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : (n+1:ℝ)*s ≤ R := by linarith
    have h2 : (n:ℝ)*s ≤ R := by linarith
    have he := h (n*s) ⟨by positivity,h2⟩ ((n+1:ℝ)*s) ⟨by positivity,h1⟩
      ((n+1+1:ℝ)*s) ⟨by positivity,hn⟩ (by ring)
    linarith [ih h1]

private theorem increment_le (ha : Scale R a) (hb : Scale R b)
    (h : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, ∀ z ∈ Icc 0 R,
      x+z = 2*y → a y + b y ≤ a x + b z) (u : ℝ) (hu : u ∈ Icc 0 R) :
    a u - a 0 ≤ b u - b 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hu.1.trans hu.2⟩
  have hbu := hb.mono h0 hu hu.1
  by_contra! hne
  obtain ⟨t,ht,ht'⟩ := exists_between (show a 0 + (b u-b 0) < a u by linarith)
  obtain ⟨v,hv,he⟩ := ha.fill 0 h0 u hu t ⟨by linarith,ht'.le⟩
  have hvu : v < u := lt_of_not_ge fun e => ht'.not_ge (he ▸ ha.mono hu hv e)
  obtain ⟨n,hn⟩ := exists_nat_gt (u/(u-v))
  let s := u / (n+1:ℝ)
  have hs : 0 ≤ s := div_nonneg hu.1 (by positivity)
  have hsn : (n+1:ℝ)*s = u := mul_div_cancel₀ _ (by positivity)
  have hsv : s ≤ u-v := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    linarith [(div_lt_iff₀ (sub_pos.mpr hvu)).mp hn]
  have hsi : s ∈ Icc 0 R := ⟨hs,by linarith [hv.1,hu.2]⟩
  have hns : (n:ℝ)*s ∈ Icc 0 R := ⟨by positivity, by linarith [hu.2]⟩
  have hsum := sum_steps h s hs n (hsn.le.trans hu.2)
  rw [hsn] at hsum
  linarith [ha.mono hv hns (by linarith), hb.mono h0 hsi hs]

theorem equal_increments (ha : Scale R a) (hb : Scale R b)
    (h : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, ∀ z ∈ Icc 0 R,
      x+z = 2*y → a y + b y ≤ a x + b z) (u : ℝ) (hu : u ∈ Icc 0 R) :
    a u - b u = a 0 - b 0 := by
  have h1 := increment_le ha hb h u hu
  have h2 := increment_le hb ha (fun x hx y hy z hz e => by
    linarith [h z hz y hy x hx (by linarith)]) u hu
  linarith

end TwoDistances.BM
