import Mathlib
import Target

open Set Filter Topology

private noncomputable def base (t : ℝ) : ℝ := 1 / (Real.exp (1 / t) - 1)

private noncomputable def baseSlope (t : ℝ) : ℝ :=
  Real.exp (1 / t) / (t ^ 2 * (Real.exp (1 / t) - 1) ^ 2)

private noncomputable def curvature (t : ℝ) : ℝ :=
  Real.exp (1 / t) / (t ^ 4 * (Real.exp (1 / t) - 1) ^ 3) *
    (Real.exp (1 / t) + 1 - 2 * t * (Real.exp (1 / t) - 1))

private theorem denominator_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (1 / t) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

private theorem exp_inv_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.exp (1 / x))
      (-(1 / t ^ 2) * Real.exp (1 / t)) t := by
  have h : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
    simpa only [one_div] using (hasDerivAt_inv ht.ne')
  simpa [mul_comm] using h.exp

private theorem has_base_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt base (baseSlope t) t := by
  have den := (denominator_pos ht).ne'
  convert ((exp_inv_deriv ht).sub_const 1).inv den using 1
  · ext x
    simp [base, one_div]
  · unfold baseSlope
    field_simp
    <;> ring

private theorem has_slope_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt baseSlope (curvature t) t := by
  have den := (denominator_pos ht).ne'
  have he := exp_inv_deriv ht
  have hd := ((hasDerivAt_id t).pow 2).mul ((he.sub_const 1).pow 2)
  convert he.div hd (mul_ne_zero (pow_ne_zero _ ht.ne') (pow_ne_zero _ den)) using 1
  · rfl
  · unfold curvature
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp
    <;> ring

private noncomputable def auxiliary₁ (x : ℝ) : ℝ := (x - 1) * Real.exp x + 1
private noncomputable def auxiliary₂ (x : ℝ) : ℝ := (x - 2) * Real.exp x + x + 2

private theorem has_auxiliary₁_deriv (x : ℝ) :
    HasDerivAt auxiliary₁ (x * Real.exp x) x := by
  convert (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).add_const 1 using 1
  · ext y
    simp [auxiliary₁, add_comm]
  · simp only [id_eq]
    ring

private theorem has_auxiliary₂_deriv (x : ℝ) :
    HasDerivAt auxiliary₂ (auxiliary₁ x) x := by
  convert ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
    (hasDerivAt_id x)).add_const 2 using 1
  · rfl
  · simp only [auxiliary₁, id_eq]
    ring

private theorem auxiliary₁_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ auxiliary₁ x := by
  have mono : MonotoneOn auxiliary₁ (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (has_auxiliary₁_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (has_auxiliary₁_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(has_auxiliary₁_deriv t).deriv]
      exact mul_nonneg (mem_Ici.mp (interior_subset ht)) (Real.exp_pos _).le
  simpa [auxiliary₁] using mono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx

private theorem auxiliary₂_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ auxiliary₂ x := by
  have mono : MonotoneOn auxiliary₂ (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (has_auxiliary₂_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (has_auxiliary₂_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(has_auxiliary₂_deriv t).deriv]
      exact auxiliary₁_nonneg (mem_Ici.mp (interior_subset ht))
  simpa [auxiliary₂] using mono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx

private theorem base_pos {t : ℝ} (ht : 0 < t) : 0 < base t := by
  exact div_pos one_pos (denominator_pos ht)

private theorem curvature_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ curvature t := by
  unfold curvature
  have den := denominator_pos ht
  apply mul_nonneg (by positivity)
  have h := mul_nonneg ht.le (auxiliary₂_nonneg (x := 1 / t) (by positivity))
  unfold auxiliary₂ at h
  convert h using 1
  field_simp
  <;> ring

private theorem one_mul_base_le_slope {t : ℝ} (ht : 0 < t) :
    base t ≤ t * baseSlope t := by
  have den := denominator_pos ht
  unfold base baseSlope
  have h := mul_nonneg ht.le (auxiliary₁_nonneg (x := 1 / t) (by positivity))
  unfold auxiliary₁ at h
  have hh : 0 ≤ Real.exp (1 / t) - t * (Real.exp (1 / t) - 1) := by
    convert h using 1
    field_simp
    <;> ring
  apply (div_le_iff₀ den).mpr
  field_simp
  nlinarith

private noncomputable def weightedBase (p t : ℝ) : ℝ := t ^ p * base t

private noncomputable def firstDerivative (p t : ℝ) : ℝ :=
  p * t ^ (p - 1) * base t + t ^ p * baseSlope t

private noncomputable def secondDerivative (p t : ℝ) : ℝ :=
  p * (p - 1) * t ^ (p - 2) * base t +
    2 * p * t ^ (p - 1) * baseSlope t + t ^ p * curvature t

private theorem weightedBase_deriv (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (weightedBase p) (firstDerivative p t) t :=
  (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul (has_base_deriv ht)

private theorem firstDerivative_deriv (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (firstDerivative p) (secondDerivative p t) t := by
  have r := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
  have r' := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')
  convert (((r'.const_mul p).mul (has_base_deriv ht)).add
    (r.mul (has_slope_deriv ht))) using 1
  · rfl
  · simp only [secondDerivative, Pi.mul_apply]
    rw [show p - 1 - 1 = p - 2 by ring]
    ring

private theorem deriv_weightedBase_deriv (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (weightedBase p)) (secondDerivative p t) t := by
  apply (firstDerivative_deriv p ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact (weightedBase_deriv p hu).deriv

private theorem power_times_t (p : ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ (p - 1) * t = t ^ p := by
  calc
    t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ p := by rw [← Real.rpow_add ht, sub_add_cancel]

private theorem weightedBase_convex_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ (Ioi 0) (weightedBase p) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
  · exact fun t ht => (weightedBase_deriv p ht).differentiableAt.differentiableWithinAt
  · exact fun t ht => (deriv_weightedBase_deriv p ht).differentiableAt.differentiableWithinAt
  · intro t ht
    change 0 < t at ht
    change 0 ≤ deriv (deriv (weightedBase p)) t
    rw [(deriv_weightedBase_deriv p ht).deriv]
    have span : base t ≤ t * baseSlope t := one_mul_base_le_slope ht
    have advance : 0 ≤ (p - 1) * base t + 2 * t * baseSlope t := by
      have grow := mul_nonneg hp (base_pos ht).le
      nlinarith [(base_pos ht).le]
    have lower := mul_nonneg (mul_nonneg hp (Real.rpow_nonneg ht.le (p - 2))) advance
    have upper := mul_nonneg (Real.rpow_nonneg ht.le p) (curvature_nonneg ht)
    have shift : t ^ (p - 2) * t = t ^ (p - 1) := by
      simpa only [show p - 1 - 1 = p - 2 by ring] using power_times_t (p - 1) ht
    have identity : secondDerivative p t =
        p * t ^ (p - 2) * ((p - 1) * base t + 2 * t * baseSlope t) +
        t ^ p * curvature t := by
      unfold secondDerivative
      calc
        _ = p * t ^ (p - 2) * ((p - 1) * base t) +
            2 * p * t ^ (p - 1) * baseSlope t + t ^ p * curvature t := by ring
        _ = _ := by rw [← shift]; ring
    rw [identity]
    exact add_nonneg lower upper

private theorem base_le_self {t : ℝ} (ht : 0 < t) : base t ≤ t := by
  have h := Real.add_one_le_exp (1 / t)
  apply (div_le_iff₀ (denominator_pos ht)).mpr
  have ht' : t * (1 / t) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h ht.le]

private theorem weightedBase_has_positive_derivative (p : ℝ) :
    ∃ x : ℝ, 0 < x ∧ 0 < firstDerivative p x := by
  let x := 1 / (1 + |p|)
  have hx : 0 < x := by dsimp [x]; positivity
  refine ⟨x, hx, ?_⟩
  have h := denominator_pos hx
  have hb : 0 < base x := base_pos hx
  have product : x * (1 + |p|) = 1 := by dsimp [x]; field_simp
  have large : (1 + |p|) * base x < x * baseSlope x := by
    unfold base baseSlope
    have Epos : 0 < Real.exp (1 / x) := Real.exp_pos _
    have factor : (1 + |p|) * (x ^ 2 * (Real.exp (1 / x) - 1)) =
        x * (Real.exp (1 / x) - 1) := by
      calc
        _ = (x * (1 + |p|)) * (x * (Real.exp (1 / x) - 1)) := by ring
        _ = _ := by rw [product, one_mul]
    calc
      (1 + |p|) * (1 / (Real.exp (1 / x) - 1))
          = x * (Real.exp (1 / x) - 1) / (x ^ 2 * (Real.exp (1 / x) - 1) ^ 2) := by
              rw [← factor]
              field_simp
      _ < x * (Real.exp (1 / x) / (x ^ 2 * (Real.exp (1 / x) - 1) ^ 2)) := by
        rw [mul_div_assoc]
        apply mul_lt_mul_of_pos_left _ hx
        exact div_lt_div_of_pos_right (sub_lt_self _ one_pos) (by positivity)
  have sign : 0 < p * base x + x * baseSlope x := by
    have hneg := mul_nonneg (show 0 ≤ p + |p| from by linarith [neg_abs_le p]) hb.le
    nlinarith
  unfold firstDerivative
  rw [← power_times_t p hx]
  have eq : p * x ^ (p - 1) * base x + x ^ (p - 1) * x * baseSlope x =
      x ^ (p - 1) * (p * base x + x * baseSlope x) := by ring
  rw [eq]
  exact mul_pos (Real.rpow_pos_of_pos hx _) sign

private theorem weightedBase_not_convex_of_neg {p : ℝ} (hp : p < 0) :
    ¬ ConvexOn ℝ (Ioi 0) (weightedBase p) := by
  intro convex
  obtain ⟨x, hx, hpos⟩ := weightedBase_has_positive_derivative p
  let L := firstDerivative p x
  have hL : 0 < L := hpos
  have limit : Tendsto (fun y : ℝ => y ^ p) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hp))
  have eventuallySmall : ∀ᶠ y : ℝ in atTop, y ^ p < L / 2 :=
    limit.eventually_lt_const (half_pos hL)
  have eventuallyLarge : ∀ᶠ y : ℝ in atTop, 2 * x < y :=
    eventually_gt_atTop (2 * x)
  obtain ⟨y, small, large⟩ := (eventuallySmall.and eventuallyLarge).exists
  have hy : 0 < y := by linarith
  have ltXY : x < y := by linarith
  have derivative_le_secant := convex.le_slope_of_hasDerivAt hx hy ltXY (weightedBase_deriv p hx)
  rw [slope_def_field] at derivative_le_secant
  have secant : L * (y - x) ≤ weightedBase p y - weightedBase p x :=
    (le_div_iff₀ (sub_pos.mpr ltXY)).mp derivative_le_secant
  have upper : weightedBase p y < (L / 2) * y := by
    unfold weightedBase
    exact (mul_le_mul_of_nonneg_left (base_le_self hy) (Real.rpow_nonneg hy.le p)).trans_lt
      (mul_lt_mul_of_pos_right small hy)
  have leftPositive : 0 < weightedBase p x :=
    mul_pos (Real.rpow_pos_of_pos hx _) (base_pos hx)
  nlinarith [mul_pos hL (show 0 < y - 2*x by linarith)]

private theorem bernoulli_convexity_range (α : ℝ) :
    ConvexOn ℝ (Ioi (0 : ℝ))
      (fun t : ℝ => Real.rpow t (α - 1) / (Real.exp (1 / t) - 1)) ↔ 1 ≤ α := by
  have eq :
      (fun t : ℝ => Real.rpow t (α - 1) / (Real.exp (1 / t) - 1)) =
        weightedBase (α - 1) := by
    funext t
    simp only [weightedBase, base, div_eq_mul_inv, one_mul]
    rfl
  rw [eq]
  constructor
  · intro h
    by_contra! e
    exact weightedBase_not_convex_of_neg (by linarith) h
  · intro h
    exact weightedBase_convex_of_nonneg (by linarith)

theorem wishpool_solution : wishpool_target_prop :=
  bernoulli_convexity_range
