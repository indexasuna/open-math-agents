import OMAStatements.S_mo_212624

-- Problem: Coupled differential equations
-- Upstream: formal-conjectures statements/mo-212624.lean:0 (declaration OMA.S_mo_212624.main)
-- Credit: @indexasuna (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_212624

private lemma continuous_integral_zero (h : ℝ → ℝ) (hh : Continuous h) :
    Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, h s) := by
  have hdiff : Differentiable ℝ (fun t : ℝ => ∫ s in (0 : ℝ)..t, h s) := fun t =>
    (intervalIntegral.integral_hasDerivAt_right
      (hh.intervalIntegrable 0 t)
      (hh.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hh.continuousAt).differentiableAt
  exact hdiff.continuous

private lemma continuous_L_integrand₁ {f g : ℝ → ℝ} (hdf : Continuous (deriv f))
    (hdg : Continuous (deriv g)) {p : Profile} (hp : Continuous p) :
    Continuous (fun s => 2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) :=
  ((continuous_const.mul hdf).mul (continuous_fst.comp hp)).add
    (hdg.mul ((continuous_fst.comp hp).add (continuous_snd.comp hp)))

private lemma continuous_L_integrand₂ {f g : ℝ → ℝ} (hdf : Continuous (deriv f))
    (hdg : Continuous (deriv g)) {p : Profile} (hp : Continuous p) :
    Continuous (fun s => 2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) :=
  ((continuous_const.mul hdg).mul (continuous_snd.comp hp)).add
    (hdf.mul ((continuous_fst.comp hp).add (continuous_snd.comp hp)))

private lemma continuous_L {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p : Profile} (hp : Continuous p) : Continuous (L f g p) := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  exact Continuous.prodMk
    (continuous_integral_zero _ (continuous_L_integrand₁ hdf hdg hp))
    (continuous_integral_zero _ (continuous_L_integrand₂ hdf hdg hp))

private lemma continuous_L_iterate {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p : Profile} (hp : Continuous p) (k : ℕ) : Continuous ((L f g)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_L hf hg ih

private lemma continuous_sum_range {q : ℕ → Profile} (hq : ∀ k, Continuous (q k)) (n : ℕ) :
    Continuous (∑ k ∈ Finset.range n, q k) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact continuous_const
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (hq n)

private lemma L_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {p q : Profile} (hp : Continuous p) (hq : Continuous q) :
    L f g (p + q) = L f g p + L f g q := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  ext t
  · change ∫ s in (0 : ℝ)..t,
        (2 * deriv f s * ((p s).1 + (q s).1) +
          deriv g s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
      (∫ s in (0 : ℝ)..t, 2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) +
      (∫ s in (0 : ℝ)..t, 2 * deriv f s * (q s).1 + deriv g s * ((q s).1 + (q s).2))
    have hsplit : (fun s => 2 * deriv f s * ((p s).1 + (q s).1) +
          deriv g s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
        (fun s => (2 * deriv f s * (p s).1 + deriv g s * ((p s).1 + (p s).2)) +
          (2 * deriv f s * (q s).1 + deriv g s * ((q s).1 + (q s).2))) := by
      ext s; ring
    rw [hsplit]
    exact intervalIntegral.integral_add
      ((continuous_L_integrand₁ hdf hdg hp).intervalIntegrable 0 t)
      ((continuous_L_integrand₁ hdf hdg hq).intervalIntegrable 0 t)
  · change ∫ s in (0 : ℝ)..t,
        (2 * deriv g s * ((p s).2 + (q s).2) +
          deriv f s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
      (∫ s in (0 : ℝ)..t, 2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) +
      (∫ s in (0 : ℝ)..t, 2 * deriv g s * (q s).2 + deriv f s * ((q s).1 + (q s).2))
    have hsplit : (fun s => 2 * deriv g s * ((p s).2 + (q s).2) +
          deriv f s * (((p s).1 + (q s).1) + ((p s).2 + (q s).2))) =
        (fun s => (2 * deriv g s * (p s).2 + deriv f s * ((p s).1 + (p s).2)) +
          (2 * deriv g s * (q s).2 + deriv f s * ((q s).1 + (q s).2))) := by
      ext s; ring
    rw [hsplit]
    exact intervalIntegral.integral_add
      ((continuous_L_integrand₂ hdf hdg hp).intervalIntegrable 0 t)
      ((continuous_L_integrand₂ hdf hdg hq).intervalIntegrable 0 t)

private lemma L_zero (f g : ℝ → ℝ) : L f g 0 = 0 := by
  ext t <;> simp [L]

private lemma L_sum_range {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {q : ℕ → Profile} (hq : ∀ k, Continuous (q k)) (n : ℕ) :
    L f g (∑ k ∈ Finset.range n, q k) = ∑ k ∈ Finset.range n, L f g (q k) := by
  induction n with
  | zero => simp [L_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [L_add hf hg (continuous_sum_range hq n) (hq n), ih]

theorem OMA.solution : type_of% @OMA.S_mo_212624.main := by
  intro f g x y hf hg _hf0 h0 hic hode
  have hcf : Continuous f := hf.continuous
  have hcg : Continuous g := hg.continuous
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hderiv_f : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable (by simp) s).hasDerivAt
  have hderiv_g : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    (hg.differentiable (by simp) s).hasDerivAt
  let p0 : Profile := fun s => (f s, 1 - f s)
  have hp0_cont : Continuous p0 := Continuous.prodMk hcf (continuous_const.sub hcf)
  have hb_cont : Continuous (b f g) :=
    Continuous.prodMk
      (continuous_const.sub (hcg.sub continuous_const))
      (hcf.sub continuous_const).neg
  have hstep : ∀ n, (fun t => (x (n + 1) t, y (n + 1) t)) =
      L f g (fun t => (x n t, y n t)) + b f g := by
    intro n
    have hxn_cont : Continuous (x n) := by
      cases n with
      | zero =>
        have hx0 : x 0 = f := funext fun t => (h0 t).1
        rw [hx0]; exact hcf
      | succ m =>
        exact Differentiable.continuous (fun t => ((hode m t).1).differentiableAt)
    have hyn_cont : Continuous (y n) := by
      cases n with
      | zero =>
        have hy0 : y 0 = fun t => 1 - f t := funext fun t => (h0 t).2
        rw [hy0]; exact continuous_const.sub hcf
      | succ m =>
        exact Differentiable.continuous (fun t => ((hode m t).2).differentiableAt)
    have hpn_cont : Continuous (fun t => (x n t, y n t)) :=
      Continuous.prodMk hxn_cont hyn_cont
    ext t
    · change x (n + 1) t =
        (∫ s in (0 : ℝ)..t, 2 * deriv f s * x n s + deriv g s * (x n s + y n s)) +
          (1 - (g t - g 0))
      have h1_cont : Continuous (fun s => 2 * deriv f s * x n s + deriv g s * (x n s + y n s)) :=
        continuous_L_integrand₁ hdf hdg hpn_cont
      have h1_sub_cont : Continuous (fun s =>
          2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s)) :=
        ((continuous_const.mul hdf).mul hxn_cont).sub
          (hdg.mul ((continuous_const.sub hxn_cont).sub hyn_cont))
      have hftc_x :
          ∫ s in (0 : ℝ)..t, (2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s)) =
            x (n + 1) t - x (n + 1) 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hode n s).1)
          (h1_sub_cont.intervalIntegrable 0 t)
      have hftc_g : ∫ s in (0 : ℝ)..t, deriv g s = g t - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv_g s)
          (hdg.intervalIntegrable 0 t)
      have hrew : (fun s => 2 * deriv f s * x n s - deriv g s * (1 - x n s - y n s)) =
          (fun s => (2 * deriv f s * x n s + deriv g s * (x n s + y n s)) - deriv g s) := by
        ext s; ring
      rw [hrew, intervalIntegral.integral_sub
        (h1_cont.intervalIntegrable 0 t)
        (hdg.intervalIntegrable 0 t), hftc_g, (hic (n + 1)).1] at hftc_x
      linarith
    · change y (n + 1) t =
        (∫ s in (0 : ℝ)..t, 2 * deriv g s * y n s + deriv f s * (x n s + y n s)) +
          (-(f t - f 0))
      have h2_cont : Continuous (fun s => 2 * deriv g s * y n s + deriv f s * (x n s + y n s)) :=
        continuous_L_integrand₂ hdf hdg hpn_cont
      have h2_sub_cont : Continuous (fun s =>
          2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s)) :=
        ((continuous_const.mul hdg).mul hyn_cont).sub
          (hdf.mul ((continuous_const.sub hxn_cont).sub hyn_cont))
      have hftc_y :
          ∫ s in (0 : ℝ)..t, (2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s)) =
            y (n + 1) t - y (n + 1) 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hode n s).2)
          (h2_sub_cont.intervalIntegrable 0 t)
      have hftc_f : ∫ s in (0 : ℝ)..t, deriv f s = f t - f 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv_f s)
          (hdf.intervalIntegrable 0 t)
      have hrew : (fun s => 2 * deriv g s * y n s - deriv f s * (1 - x n s - y n s)) =
          (fun s => (2 * deriv g s * y n s + deriv f s * (x n s + y n s)) - deriv f s) := by
        ext s; ring
      rw [hrew, intervalIntegral.integral_sub
        (h2_cont.intervalIntegrable 0 t)
        (hdf.intervalIntegrable 0 t), hftc_f, (hic (n + 1)).2] at hftc_y
      linarith
  have hmain : ∀ n, (fun t => (x n t, y n t)) =
      (L f g)^[n] p0 + ∑ k ∈ Finset.range n, (L f g)^[k] (b f g) := by
    intro n
    induction n with
    | zero =>
      ext t <;> simp [p0, (h0 t).1, (h0 t).2]
    | succ n ih =>
      rw [hstep n, ih]
      have h1_cont : Continuous ((L f g)^[n] p0) := continuous_L_iterate hf hg hp0_cont n
      have h2_cont : Continuous (∑ k ∈ Finset.range n, (L f g)^[k] (b f g)) :=
        continuous_sum_range (fun k => continuous_L_iterate hf hg hb_cont k) n
      rw [L_add hf hg h1_cont h2_cont]
      rw [L_sum_range hf hg (fun k => continuous_L_iterate hf hg hb_cont k) n]
      have hiter_p0 : L f g ((L f g)^[n] p0) = (L f g)^[n + 1] p0 := by
        rw [Function.iterate_succ_apply']
      have hiter_sum : (∑ k ∈ Finset.range n, L f g ((L f g)^[k] (b f g))) =
          ∑ k ∈ Finset.range n, (L f g)^[k + 1] (b f g) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Function.iterate_succ_apply']
      rw [hiter_p0, hiter_sum, Finset.sum_range_succ']
      simp [add_assoc]
  intro n t
  exact congrFun (hmain n) t
