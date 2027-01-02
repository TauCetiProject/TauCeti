/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Frobenius.Factorization
public import TauCeti.RingTheory.FormalGroup.Logarithm.InfiniteHeight
public import TauCeti.RingTheory.Henselian.Strict
import TauCeti.RingTheory.FormalGroup.Hom.Defect
import TauCeti.RingTheory.FormalGroup.Obstruction
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Classification of formal group laws by height

Let `p` be a prime. Lazard's theorem says that over a separably closed field `K` of characteristic
`p`, two commutative formal group laws are isomorphic exactly when they have the same height
(`FormalGroup.height_eq_height_iff_nonempty_formalGroupIso`). In finite nonzero height the field may
be replaced by any strictly henselian local ring `R`, provided the laws have *exact* height `h`
(`FormalGroup.HasExactHeight`): the coefficients of `X^(pⁱ)` in the `p`-series vanish for `i < h`,
and that of `X^(p ^ h)` is a unit
(`FormalGroup.HasExactHeight.nonempty_formalGroupIso_iff`). This file proves the statement over `R`
and deduces the one over `K`, where in height `⊤` both laws are isomorphic to the additive law by
`FormalGroup.height_eq_top_iff_nonempty_formalGroupIso_𝔾ₐ`.

Let `F` and `G` be commutative laws over `R` of exact height `h ≠ 0`, and write `q = p ^ h`. Then
`p = 0` in `R`. An isomorphism `f : F → G` is built degree by degree. Suppose the homomorphism
defect `Φ(X, Y) = f(F(X, Y)) - G(f(X), f(Y))` (`FormalGroup.homDefect`) vanishes below degree
`n ≥ 2`. Its degree-`n` part is `r C_n` for the Lazard cocycle `C_n`
(`FormalGroup.exists_homogeneousComponent_homDefect_eq_smul_lazardCocycle`), and replacing `f` by
`f + c Xⁿ` adds `c ((X + Y)ⁿ - Xⁿ - Yⁿ) = c d_n C_n` to it.

* If `n` is not a power of `p`, then `d_n` is a unit in `R` and a suitable `c` cancels the defect.
* If `n = pᵏ`, then `d_n = p = 0` and adding `c Xⁿ` does not change the degree-`n` defect. Instead
  `r` is forced: `-r` is the coefficient of `Xⁿ` in `f([p]_F(X)) - [p]_G(f(X))`
  (`FormalGroup.homogeneousComponent_homDefect_eq_smul_lazardCocycle`). This series vanishes
  below degree `q`, and its coefficient of `X^(m q)` only involves the coefficients of `f` up to
  degree `m`. Since `[p]_G(X) = ψ(X^q)` for an isomorphism `ψ` (`FormalGroup.heightFrobeniusIso`),
  that coefficient changes by `c uᵐ - v c^q` when `f` is replaced by `f + c Xᵐ`, where the units
  `u`, `v` are the coefficients of `X^q` in `[p]_F`, `[p]_G`. So the free coefficient of `f` in
  degree `m = pʲ` can be chosen, as a root of the polynomial `-v x^q + uᵐ x + a`, to make the
  coefficient of `X^(m q)` vanish, and then `r = 0` in degree `pʲ q`. The derivative of this
  polynomial is the unit `uᵐ`, so it has a root in the separably closed residue field, and the root
  lifts to `R` by Hensel's lemma
  (`TauCeti.IsStrictlyHenselianLocalRing.exists_root_C_mul_X_pow_add_C_mul_X_add_C`). This is where
  the hypothesis on `R` is used; the linear coefficient of `f` is a unit root of
  `v x^(q - 1) = u`.

The defect is then zero in the limit, and `f` is an isomorphism since its linear coefficient is
a unit. The case `G = 𝔾ₐ`, `[p]_F = 0` of the same obstruction argument constructs the normalised
logarithm in `TauCeti.RingTheory.FormalGroup.Logarithm.InfiniteHeight`.

Lurie deduces the statement over `R` from the fact that the scheme of isomorphisms from `F` to `G`
is a limit of finite étale covers of `Spec R`; the proof here solves the corresponding equations
directly.

## Main results

* `FormalGroup.HasExactHeight.nonempty_formalGroupIso_iff`: over a strictly henselian local ring, a
  commutative formal group law is isomorphic to one of exact height `h ≠ 0` exactly when it has
  exact height `h`.
* `FormalGroup.height_eq_height_iff_nonempty_formalGroupIso`: over a separably closed field of
  characteristic `p`, commutative formal group laws are isomorphic exactly when their heights
  agree.

## References

* M. Lazard, *Sur les groupes de Lie formels à un paramètre*, Bull. Soc. Math. France 83 (1955).
* A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Chapter III, §2.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Theorem A2.2.11.
* J. Lurie, *Chromatic Homotopy Theory* (Harvard lecture notes, 2010), Lecture 13, Theorem 11.
-/

public section

open MvPowerSeries

namespace FormalGroup

section CommRing

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p] {F G : FormalGroup R}
  [F.IsComm] [G.IsComm] {h : ℕ}

/-- The failure `f([p]_F(X)) - [p]_G(f(X))` of `f` to commute with multiplication by `p`. -/
private noncomputable def pSeriesError (F G : FormalGroup R) (p : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.subst (F.nsmulSeries p) f - PowerSeries.subst f (G.nsmulSeries p)

omit hp [CharP R p] [F.IsComm] [G.IsComm] in
/-- The `p`-series failure of zero vanishes. -/
private theorem pSeriesError_zero : pSeriesError F G p 0 = 0 := by
  rw [pSeriesError, PowerSeries.subst_zero, PowerSeries.subst_zero_of_constantCoeff_zero
    (G.constantCoeff_nsmulSeries p), sub_zero]

omit [CharP R p] [F.IsComm] [G.IsComm] in
/-- A series with zero constant coefficient has zero constant coefficient after raising to the
power `p ^ h`. -/
private theorem constantCoeff_pow_eq_zero (x : PowerSeries R)
    (hx : PowerSeries.constantCoeff x = 0) :
    constantCoeff (x ^ p ^ h : MvPowerSeries Unit R) = 0 := by
  rw [map_pow, ← PowerSeries.constantCoeff_eq, hx, zero_pow (pow_ne_zero h hp.out.ne_zero)]

omit hp [CharP R p] [F.IsComm] [G.IsComm] in
/-- Composing `c Xᴹ` with `[p]_F` gives a series whose coefficient of `X ^ (M p ^ h)` is `c uᴹ`,
where `u` is the coefficient of `X ^ (p ^ h)` in `[p]_F`. -/
private theorem coeff_subst_nsmulSeries_smul_X_pow (hF : F.HasExactHeight p h) (M : ℕ) (c : R) :
    PowerSeries.coeff (M * p ^ h) (PowerSeries.subst (F.nsmulSeries p)
      (c • PowerSeries.X ^ M : PowerSeries R)) =
        c * PowerSeries.coeff (p ^ h) (F.nsmulSeries p) ^ M := by
  have hFp' := PowerSeries.HasSubst.of_constantCoeff_zero' (F.constantCoeff_nsmulSeries p)
  obtain ⟨w, hw⟩ := PowerSeries.X_pow_dvd_iff_le_order.mpr hF.le_order_nsmulSeries
  rw [PowerSeries.subst_smul hFp', PowerSeries.subst_pow hFp', PowerSeries.subst_X hFp', hw,
    mul_pow, ← pow_mul, PowerSeries.coeff_smul, mul_comm (p ^ h) M]
  simp [PowerSeries.coeff_X_pow_mul']

omit [F.IsComm] in
/-- The coefficients of `f([p]_F(X)) - [p]_G(f(X))` in degrees below `(M + 1) p ^ h` only depend
on the coefficients of `f` in degrees at most `M`. -/
private theorem le_order_pSeriesError_sub (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h)
    {f g : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0)
    (hg : PowerSeries.constantCoeff g = 0) {M : ℕ} (hfg : (M : ℕ∞) ≤ (f - g).order) :
    ((M * p ^ h : ℕ) : ℕ∞) ≤ (pSeriesError F G p f - pSeriesError F G p g).order := by
  have : CharP (PowerSeries R) p := charP_of_injective_ringHom PowerSeries.C_injective p
  set ψ := (G.heightFrobeniusIso hG).toHom.toPowerSeries
  have hψ : constantCoeff (ψ : MvPowerSeries Unit R) = 0 :=
    (G.heightFrobeniusIso hG).toHom.zero_constantCoeff
  have hq₀ := constantCoeff_pow_eq_zero (R := R) (p := p) (h := h)
  -- `f(X) - g(X)` composed with `[p]_F`, of order `p ^ h`
  have h₁ : ((M * p ^ h : ℕ) : ℕ∞) ≤
      MvPowerSeries.order (PowerSeries.subst (F.nsmulSeries p) (f - g)) := by
    rw [mul_comm M, Nat.cast_mul]
    exact (mul_le_mul' (hF.le_order_nsmulSeries.trans_eq PowerSeries.order_eq_order) hfg).trans <|
      PowerSeries.le_order_subst _ (.of_constantCoeff_zero' (F.constantCoeff_nsmulSeries p)) _
  -- `ψ(f ^ (p ^ h)) - ψ(g ^ (p ^ h))`, where `f ^ (p ^ h) - g ^ (p ^ h) = (f - g) ^ (p ^ h)`
  have h₂ : ((M * p ^ h : ℕ) : ℕ∞) ≤ MvPowerSeries.order
      (PowerSeries.subst (f ^ p ^ h) ψ - PowerSeries.subst (g ^ p ^ h) ψ) := by
    have hpow : ((M * p ^ h : ℕ) : ℕ∞) ≤
        MvPowerSeries.order ((f ^ p ^ h - g ^ p ^ h : PowerSeries R)) := by
      rw [← sub_pow_char_pow, ← PowerSeries.order_eq_order]
      refine (PowerSeries.le_order_pow _ _).trans' ?_
      rw [nsmul_eq_mul, mul_comm M]
      push_cast
      gcongr
    simpa [PowerSeries.subst_def] using MvPowerSeries.le_order_subst_sub_subst (H := ψ) (k := 1)
      (one_le_order_iff_constCoeff_eq_zero.mpr hψ)
      (a := fun _ ↦ (f ^ p ^ h : PowerSeries R)) (b := fun _ ↦ (g ^ p ^ h : PowerSeries R))
      (hasSubst_of_constantCoeff_zero fun _ ↦ hq₀ f hf)
      (hasSubst_of_constantCoeff_zero fun _ ↦ hq₀ g hg) (fun _ ↦ hq₀ f hf) (fun _ ↦ hq₀ g hg)
      fun _ ↦ hpow
  have hsplit : pSeriesError F G p f - pSeriesError F G p g =
      PowerSeries.subst (F.nsmulSeries p) (f - g) -
        (PowerSeries.subst (f ^ p ^ h) ψ - PowerSeries.subst (g ^ p ^ h) ψ) := by
    rw [pSeriesError, pSeriesError,
      G.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hG (.of_constantCoeff_zero' hf),
      G.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hG (.of_constantCoeff_zero' hg),
      PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero'
        (F.constantCoeff_nsmulSeries p))]
    ring
  rw [hsplit, PowerSeries.order_eq_order]
  exact le_order_sub h₁ h₂

omit [F.IsComm] in
/-- **The `p`-series failure under a perturbation in degree `M`.** Replacing `f` by `f + c Xᴹ`
changes the coefficient of `X^(M p ^ h)` in `f([p]_F(X)) - [p]_G(f(X))` by `c uᴹ - v c^(p ^ h)`,
where `u` and `v` are the coefficients of `X^(p ^ h)` in `[p]_F` and `[p]_G`. -/
private theorem coeff_pSeriesError_add (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) {M : ℕ} (hM : M ≠ 0) (c : R) :
    PowerSeries.coeff (M * p ^ h) (pSeriesError F G p (f + c • PowerSeries.X ^ M)) =
      PowerSeries.coeff (M * p ^ h) (pSeriesError F G p f) +
        c * PowerSeries.coeff (p ^ h) (F.nsmulSeries p) ^ M -
          PowerSeries.coeff (p ^ h) (G.nsmulSeries p) * c ^ p ^ h := by
  have : CharP (PowerSeries R) p := charP_of_injective_ringHom PowerSeries.C_injective p
  set q := p ^ h
  set ψ := (G.heightFrobeniusIso hG).toHom.toPowerSeries
  have hq₀ := constantCoeff_pow_eq_zero (R := R) (p := p) (h := h)
  have hcX : PowerSeries.constantCoeff (c • PowerSeries.X ^ M : PowerSeries R) = 0 := by
    simp [hM]
  have hfc : PowerSeries.constantCoeff (f + c • PowerSeries.X ^ M) = 0 := by
    rw [map_add, hf, hcX, _root_.add_zero]
  have hFp := F.constantCoeff_nsmulSeries p
  have hFp' := PowerSeries.HasSubst.of_constantCoeff_zero' hFp
  -- the perturbation composed with `[p]_F`: `c [p]_F ^ M`, whose coefficient is `c uᴹ`
  have hF₁ := coeff_subst_nsmulSeries_smul_X_pow hF M c
  -- `ψ((f + c Xᴹ) ^ q) - ψ(f ^ q) = ψ(f ^ q + c ^ q X^(M q)) - ψ(f ^ q)`, of coefficient `v c ^ q`
  have hdiff : (f + c • PowerSeries.X ^ M) ^ q - f ^ q =
      (c ^ q • PowerSeries.X ^ (M * q) : PowerSeries R) := by
    rw [add_pow_char_pow, smul_pow, ← pow_mul, add_sub_cancel_left]
  have hord : ((M * q : ℕ) : ℕ∞) ≤ MvPowerSeries.order
      ((f + c • PowerSeries.X ^ M) ^ q - f ^ q : PowerSeries R) := by
    rw [hdiff, ← PowerSeries.order_eq_order]
    exact PowerSeries.nat_le_order _ _ fun i hi ↦ by simp [PowerSeries.coeff_X_pow, hi.ne]
  have hG₁ := MvPowerSeries.coeff_subst_sub_subst_of_degree_le ψ
    (a := fun _ ↦ ((f + c • PowerSeries.X ^ M) ^ q : PowerSeries R))
    (b := fun _ ↦ (f ^ q : PowerSeries R))
    (fun _ ↦ hq₀ _ hfc) (fun _ ↦ hq₀ f hf)
    (fun _ ↦ hord) (e := Finsupp.single () (M * q)) (by simp)
  have hG₁' : PowerSeries.coeff (M * q) (PowerSeries.subst ((f + c • PowerSeries.X ^ M) ^ q) ψ -
      PowerSeries.subst (f ^ q) ψ) = PowerSeries.coeff 1 ψ * c ^ q := by
    rw [PowerSeries.coeff_def (by simp : Finsupp.single () (M * q) () = M * q),
      PowerSeries.subst_def, PowerSeries.subst_def, hG₁, Fintype.sum_unique, hdiff,
      ← PowerSeries.coeff_def (by simp : Finsupp.single () (M * q) () = M * q),
      ← PowerSeries.coeff_def (by simp : Finsupp.single (default : Unit) 1 () = 1)]
    simp
  have hv : PowerSeries.coeff 1 ψ = PowerSeries.coeff q (G.nsmulSeries p) := by
    rw [coeff_heightFrobeniusIso, mul_one]
  have hsplit : pSeriesError F G p (f + c • PowerSeries.X ^ M) - pSeriesError F G p f =
      PowerSeries.subst (F.nsmulSeries p) (c • PowerSeries.X ^ M : PowerSeries R) -
        (PowerSeries.subst ((f + c • PowerSeries.X ^ M) ^ q) ψ - PowerSeries.subst (f ^ q) ψ) := by
    rw [pSeriesError, pSeriesError,
      G.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hG (.of_constantCoeff_zero' hf),
      G.subst_nsmulSeries_eq_subst_pow_heightFrobeniusIso hG (.of_constantCoeff_zero' hfc),
      PowerSeries.subst_add hFp']
    ring
  have h := congrArg (PowerSeries.coeff (M * q)) hsplit
  rw [map_sub, map_sub, hF₁, hG₁', hv] at h
  linear_combination h

omit [F.IsComm] in
/-- Below degree `p ^ h`, the `p`-series failure vanishes. -/
private theorem coeff_pSeriesError_of_lt (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) {n : ℕ} (hn : n < p ^ h) :
    PowerSeries.coeff n (pSeriesError F G p f) = 0 := by
  have h₀ : pSeriesError F G p 0 = 0 := pSeriesError_zero
  have := le_order_pSeriesError_sub hF hG hf (map_zero _) (M := 1)
    (by simpa using PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hf)
  rw [h₀, sub_zero, one_mul] at this
  exact PowerSeries.coeff_of_lt_order _ (this.trans_lt' (by exact_mod_cast hn))

/-- Let `f` be a homomorphism from `F` to `G` up to degree `N`, with `N + 1 = pᵏ`, whose
`p`-series failure vanishes in the degrees `pʲ p ^ h` with `pʲ ≤ N`. Then the degree-`N + 1` part
of the homomorphism defect vanishes. -/
private theorem homogeneousComponent_homDefect_eq_zero_of_pow (hh : h ≠ 0)
    (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) {N k : ℕ} (hk : N + 1 = p ^ k)
    (hΦ : ((N + 1 : ℕ) : ℕ∞) ≤ (F.homDefect G f).order)
    (hP : ∀ j, p ^ j ≤ N → PowerSeries.coeff (p ^ j * p ^ h) (pSeriesError F G p f) = 0) :
    homogeneousComponent (N + 1) (F.homDefect G f) = 0 := by
  have hp' := hp.out
  have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
  have hP₀ : PowerSeries.coeff (N + 1) (pSeriesError F G p f) = 0 := by
    rcases lt_or_ge k h with hkh | hkh
    · exact coeff_pSeriesError_of_lt hF hG hf (hk ▸ Nat.pow_lt_pow_right hp'.one_lt hkh)
    · rw [hk, ← Nat.pow_sub_mul_pow p hkh]
      refine hP (k - h) ?_
      have := Nat.pow_lt_pow_right hp'.one_lt (show k - h < k by omega)
      omega
  rw [hk, homogeneousComponent_homDefect_eq_smul_lazardCocycle hf hp' hpR (hk ▸ hΦ),
    ← neg_sub, map_neg, ← pSeriesError, ← hk, hP₀, neg_zero, zero_smul, MvPolynomial.coe_zero]

/-- **The inductive step.** Let `F` and `G` have the same exact height `h ≠ 0` over a strictly
henselian local ring, and let `f` be a homomorphism from `F` to `G` up to degree `N`, whose
`p`-series failure vanishes in the degrees `pʲ p ^ h` with `pʲ ≤ N`. Then for a suitable `c`,
`f + c X^(N + 1)` has the same properties with `N + 1` in place of `N`.

In degree `M = N + 1` the defect is `r C_M`. If `M` is not a power of `p`, then `C_M` is a unit
multiple of `(X + Y)ᴹ - Xᴹ - Yᴹ` and `c` is chosen to cancel it. If `M = pᵏ`, then `r = 0`, since
`-r` is the coefficient of `Xᴹ` in the `p`-series failure, which vanishes below degree `p ^ h` and
by assumption at `M = p^(k - h) p ^ h` otherwise; now `c` is a root of the separable polynomial
`-v x^(p ^ h) + uᴹ x + a` that makes the `p`-series failure vanish in degree `M p ^ h`. -/
private theorem exists_le_order_homDefect_add [TauCeti.IsStrictlyHenselianLocalRing R] (hh : h ≠ 0)
    (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) {N : ℕ}
    (hΦ : ((N + 1 : ℕ) : ℕ∞) ≤ (F.homDefect G f).order)
    (hP : ∀ j, p ^ j ≤ N → PowerSeries.coeff (p ^ j * p ^ h) (pSeriesError F G p f) = 0) :
    ∃ c : R, ((N + 2 : ℕ) : ℕ∞) ≤ (F.homDefect G (f + c • PowerSeries.X ^ (N + 1))).order ∧
      ∀ j, p ^ j ≤ N + 1 → PowerSeries.coeff (p ^ j * p ^ h)
        (pSeriesError F G p (f + c • PowerSeries.X ^ (N + 1))) = 0 := by
  have hp' := hp.out
  have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
  set M := N + 1
  have hXM (c : R) : (M : ℕ∞) ≤ (f + c • PowerSeries.X ^ M - f).order := by
    rw [add_sub_cancel_left]
    exact PowerSeries.nat_le_order _ _ fun i hi ↦ by simp [PowerSeries.coeff_X_pow, hi.ne]
  have hfc (c : R) : PowerSeries.constantCoeff (f + c • PowerSeries.X ^ M) = 0 := by
    simp [hf, M]
  -- the `p`-series failure is unchanged in degrees `pʲ p ^ h` with `pʲ < M`
  have hlow (c : R) {j : ℕ} (hj : p ^ j < M) : PowerSeries.coeff (p ^ j * p ^ h)
      (pSeriesError F G p (f + c • PowerSeries.X ^ M)) = 0 := by
    rw [← sub_add_cancel (pSeriesError F G p (f + c • PowerSeries.X ^ M)) (pSeriesError F G p f),
      map_add, hP j (by omega), _root_.add_zero, PowerSeries.coeff_of_lt_order]
    exact (le_order_pSeriesError_sub hF hG (hfc c) hf (hXM c)).trans_lt' (by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hj (pow_pos hp'.pos h))
  by_cases hpow : ∃ k, M = p ^ k
  · obtain ⟨k, hk⟩ := hpow
    -- the defect in degree `M = pᵏ` is read off the `p`-series failure, which vanishes there
    have hΦ₀ := homogeneousComponent_homDefect_eq_zero_of_pow hh hF hG hf hk hΦ hP
    -- choose `c` to make the `p`-series failure vanish in degree `M p ^ h`
    obtain ⟨c, hc⟩ :=
      TauCeti.IsStrictlyHenselianLocalRing.exists_root_C_mul_X_pow_add_C_mul_X_add_C
      (-PowerSeries.coeff (p ^ h) (G.nsmulSeries p))
      (PowerSeries.coeff (p ^ h) (F.nsmulSeries p) ^ M)
      (PowerSeries.coeff (M * p ^ h) (pSeriesError F G p f))
      (by rw [Nat.cast_pow, hpR, zero_pow hh]; exact zero_mem _)
      ((hF.isUnit_coeff_nsmulSeries hp').pow M)
    refine ⟨c, ?_, fun j hj ↦ ?_⟩
    · -- adding `c Xᴹ` changes the defect in degree `M` by `c ((X + Y)ᴹ - Xᴹ - Yᴹ)`, which is `0`,
      -- since `(X + Y) ^ pᵏ = X ^ pᵏ + Y ^ pᵏ` in characteristic `p`
      have hM' := le_order_homDefect_sub_smul_X_pow hf hΦ (-c)
      rw [neg_smul, sub_neg_eq_add] at hM'
      refine succ_le_order_of_homogeneousComponent_eq_zero hM' ?_
      rw [← sub_add_cancel (F.homDefect G (f + c • PowerSeries.X ^ M)) (F.homDefect G f), map_add,
        homogeneousComponent_homDefect_add_sub (n := M) hf (by omega), hΦ₀, _root_.add_zero, hk,
        add_pow_char_pow]
      simp
    · rcases hj.lt_or_eq with hj | hj
      · exact hlow c hj
      · rw [hj, coeff_pSeriesError_add hF hG hf (by omega)]
        linear_combination hc
  · -- `d_M` is prime to `p`, hence a unit
    obtain ⟨c, hc⟩ := exists_succ_le_order_homDefect_sub_smul_X_pow
      (TauCeti.isUnit_lazardGcd hp' hpR (by omega) hpow) hf hΦ
    exact ⟨-c, by rwa [neg_smul, ← sub_eq_add_neg],
      fun j hj ↦ hlow _ (hj.lt_of_ne fun h ↦ hpow ⟨j, h.symm⟩)⟩

section Construction

/-- The approximations to an isomorphism: starting from `c₁ X`, step `n` adds the multiple
`c n g • X ^ (n + 2)` of the current approximation `g`. -/
private noncomputable def approx (c₁ : R) (c : ℕ → PowerSeries R → R) : ℕ → PowerSeries R
  | 0 => c₁ • PowerSeries.X ^ 1
  | n + 1 => approx c₁ c n + c n (approx c₁ c n) • PowerSeries.X ^ (n + 2)

/-- A unit root of `v x ^ (p ^ h - 1) = u`, where `u` and `v` are the coefficients of
`X ^ (p ^ h)` in `[p]_F` and `[p]_G`; it is the linear coefficient of the isomorphism. -/
private theorem exists_isUnit_mul_pow_sub_one_eq [TauCeti.IsStrictlyHenselianLocalRing R]
    (hh : h ≠ 0) (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h) :
    ∃ c₁ : R, IsUnit c₁ ∧ PowerSeries.coeff (p ^ h) (G.nsmulSeries p) * c₁ ^ (p ^ h - 1) =
      PowerSeries.coeff (p ^ h) (F.nsmulSeries p) := by
  have hq : 1 < p ^ h := Nat.one_lt_pow hh hp.out.one_lt
  have hu := hF.isUnit_coeff_nsmulSeries hp.out
  obtain ⟨v, hv⟩ := hG.isUnit_coeff_nsmulSeries hp.out
  have hn : IsUnit ((p ^ h - 1 : ℕ) : R) := by
    rw [Nat.cast_sub hq.le, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hh, Nat.cast_one, zero_sub]
    exact isUnit_one.neg
  obtain ⟨c₁, hc₁⟩ := TauCeti.IsStrictlyHenselianLocalRing.exists_pow_eq hn (v⁻¹.isUnit.mul hu)
  exact ⟨c₁, (isUnit_pow_iff (by omega)).mp (hc₁ ▸ v⁻¹.isUnit.mul hu),
    by rw [hc₁, ← hv, Units.mul_inv_cancel_left]⟩

omit [F.IsComm] in
/-- The first approximation `c₁ X`, where `v c₁ ^ (p ^ h - 1) = u`, has homomorphism defect
vanishing below degree `2` (it is a homomorphism up to degree `1`) and satisfies the
`p`-series condition in degree `p ^ h`. -/
private theorem approx_zero_spec (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h) {c₁ : R}
    (hc₁ : PowerSeries.coeff (p ^ h) (G.nsmulSeries p) * c₁ ^ (p ^ h - 1) =
      PowerSeries.coeff (p ^ h) (F.nsmulSeries p)) :
    PowerSeries.constantCoeff (c₁ • PowerSeries.X ^ 1 : PowerSeries R) = 0 ∧
      PowerSeries.coeff 1 (c₁ • PowerSeries.X ^ 1 : PowerSeries R) = c₁ ∧
      ((2 : ℕ) : ℕ∞) ≤ (F.homDefect G (c₁ • PowerSeries.X ^ 1 : PowerSeries R)).order ∧
      ∀ j, p ^ j ≤ 1 → PowerSeries.coeff (p ^ j * p ^ h)
        (pSeriesError F G p (c₁ • PowerSeries.X ^ 1 : PowerSeries R)) = 0 := by
  have hp' := hp.out
  have h₀ : (c₁ • PowerSeries.X ^ 1 : PowerSeries R) = 0 + c₁ • PowerSeries.X ^ 1 := by
    rw [_root_.zero_add]
  refine ⟨by simp, by simp, F.two_le_order_homDefect G (by simp), fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by
    by_contra hj₀
    have := Nat.one_lt_pow hj₀ hp'.one_lt
    omega
  have hc₁q : c₁ ^ p ^ h = c₁ ^ (p ^ h - 1) * c₁ :=
    (pow_sub_one_mul (pow_ne_zero h hp'.ne_zero) c₁).symm
  rw [h₀, pow_zero, one_mul, ← one_mul (p ^ h),
    coeff_pSeriesError_add hF hG (map_zero _) one_ne_zero, pSeriesError_zero, map_zero,
    _root_.zero_add, pow_one, hc₁q]
  linear_combination -c₁ * hc₁

/-- **Existence of an isomorphism.** Two commutative formal group laws of the same exact height
`h ≠ 0` over a strictly henselian local ring are related by a homomorphism whose linear coefficient
is a unit. It is the limit of the approximations built by `exists_le_order_homDefect_add`, starting
from `c₁ X` with `v c₁ ^ (p ^ h - 1) = u`, where `u` and `v` are the coefficients of `X^(p ^ h)` in
`[p]_F` and `[p]_G`. -/
private theorem exists_formalGroupHom_isUnit_coeff_one [TauCeti.IsStrictlyHenselianLocalRing R]
    (hh : h ≠ 0) (hF : F.HasExactHeight p h) (hG : G.HasExactHeight p h) :
    ∃ f : TauCeti.FormalGroupHom F G, IsUnit (PowerSeries.coeff 1 f.toPowerSeries) := by
  obtain ⟨c₁, hc₁₀, hc₁⟩ := exists_isUnit_mul_pow_sub_one_eq hh hF hG
  choose! c hc using fun (n : ℕ) (g : PowerSeries R) (hg : PowerSeries.constantCoeff g = 0)
    (hΦ : ((n + 2 : ℕ) : ℕ∞) ≤ (F.homDefect G g).order)
    (hP : ∀ j, p ^ j ≤ n + 1 → PowerSeries.coeff (p ^ j * p ^ h) (pSeriesError F G p g) = 0) ↦
    exists_le_order_homDefect_add hh hF hG hg (N := n + 1) hΦ hP
  -- `approx c₁ c n` is a homomorphism up to degree `n + 2` with the required `p`-series property
  have key (n : ℕ) : PowerSeries.constantCoeff (approx c₁ c n) = 0 ∧
      PowerSeries.coeff 1 (approx c₁ c n) = c₁ ∧
      ((n + 2 : ℕ) : ℕ∞) ≤ (F.homDefect G (approx c₁ c n)).order ∧
      ∀ j, p ^ j ≤ n + 1 →
        PowerSeries.coeff (p ^ j * p ^ h) (pSeriesError F G p (approx c₁ c n)) = 0 := by
    induction n with
    | zero => simpa only [approx, Nat.zero_add] using approx_zero_spec hF hG hc₁
    | succ n ih =>
      obtain ⟨h₀, h₁, hord, hP⟩ := ih
      obtain ⟨hord', hP'⟩ := hc n (approx c₁ c n) h₀ hord hP
      refine ⟨by simp [approx, h₀], ?_, hord', hP'⟩
      rw [approx, map_add, h₁, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      simp
  -- the limit of the approximations is a homomorphism
  obtain ⟨f, hlim⟩ := PowerSeries.exists_forall_le_order_sub (f := approx c₁ c) fun n ↦ by
    rw [approx, add_sub_cancel_left]
    refine PowerSeries.nat_le_order _ _ fun i hi ↦ ?_
    simp [PowerSeries.coeff_X_pow, show i ≠ n + 2 by omega]
  have hcoeff {m n : ℕ} (hm : m < n) :
      PowerSeries.coeff m f = PowerSeries.coeff m (approx c₁ c n) := by
    rw [← sub_eq_zero, ← map_sub]
    exact PowerSeries.coeff_of_lt_order m ((hlim n).trans_lt' (by exact_mod_cast hm))
  have hf₀ : PowerSeries.constantCoeff f = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff (n := 1) one_pos,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (key 1).1]
  have hΦ : F.homDefect G f = 0 := by
    refine order_eq_top_iff.mp (top_le_iff.mp (ENat.forall_natCast_le_iff_le.mp fun m _ ↦ ?_))
    have h := le_order_add ((key m).2.2.1.trans' (by exact_mod_cast (by omega : m ≤ m + 2)))
      (le_order_homDefect_sub (F := F) (G := G) (key m).1 (hlim m))
    rwa [add_sub_cancel] at h
  refine ⟨TauCeti.FormalGroupHom.ofHomDefectEqZero hf₀ hΦ, ?_⟩
  rw [TauCeti.FormalGroupHom.ofHomDefectEqZero_toPowerSeries, hcoeff (n := 2) one_lt_two,
    (key 2).2.1]
  exact hc₁₀

end Construction

end CommRing

/-- **Uniqueness of formal group laws of exact height over strictly henselian local rings.** Let `R`
be a strictly henselian local ring, `p` a prime and `F` a commutative formal group law over `R` of
exact height `h ≠ 0`. A commutative formal group law `G` over `R` is isomorphic to `F` exactly when
it also has exact height `h`. Neither hypothesis on `R` and `h` can be dropped: a law over `𝔽_p` may
only become isomorphic to `F` over an extension, and for `h = 0` the prime `p` is invertible in `R`
and there is no condition at the residue characteristic. -/
theorem HasExactHeight.nonempty_formalGroupIso_iff {R : Type*} [CommRing R]
    [TauCeti.IsStrictlyHenselianLocalRing R] {p h : ℕ} (hp : p.Prime) (hh : h ≠ 0)
    {F G : FormalGroup R} [F.IsComm] [G.IsComm] (hF : F.HasExactHeight p h) :
    Nonempty (TauCeti.FormalGroupIso F G) ↔ G.HasExactHeight p h := by
  refine ⟨fun ⟨e⟩ ↦ e.hasExactHeight_iff.mp hF, fun hG ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (hF.natCast_eq_zero hh)
  obtain ⟨f, hf⟩ := exists_formalGroupHom_isUnit_coeff_one hh hF hG
  exact ⟨f.toIso hf⟩

/-- **Lazard's classification of formal group laws by height.** Over a separably closed field `K`
of characteristic `p`, two commutative formal group laws are isomorphic exactly when they have the
same height. In height `⊤` both are isomorphic to the additive formal group law. -/
theorem height_eq_height_iff_nonempty_formalGroupIso {K : Type*} [Field K] [IsSepClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (F G : FormalGroup K) [F.IsComm] [G.IsComm] :
    F.height p = G.height p ↔ Nonempty (TauCeti.FormalGroupIso F G) := by
  refine ⟨fun hFG ↦ ?_, fun ⟨e⟩ ↦ e.height_eq p⟩
  cases hG : G.height p with
  | top =>
    obtain ⟨e⟩ := (height_eq_top_iff_nonempty_formalGroupIso_𝔾ₐ F).mp (hFG.trans hG)
    obtain ⟨e'⟩ := (height_eq_top_iff_nonempty_formalGroupIso_𝔾ₐ G).mp hG
    exact ⟨e.trans e'.symm⟩
  | coe h =>
    have hp : p.Prime := Fact.out
    exact (((hasExactHeight_iff_height_eq hp.ne_one).mpr
      (hFG.trans hG)).nonempty_formalGroupIso_iff hp (G.ne_zero_of_height_eq_natCast hG)).mpr
        ((hasExactHeight_iff_height_eq hp.ne_one).mpr hG)

end FormalGroup
