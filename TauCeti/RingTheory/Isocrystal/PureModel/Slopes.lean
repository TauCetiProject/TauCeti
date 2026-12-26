/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.Isocrystal.PureModel.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Algebra.Tower
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# The slope of a pure model

A Frobenius module `(M, Φ)` with a `(c, d)`-pure model `M₀` (`LinearMap.IsPureModel`) has only one
slope. If `Φ ^ r x = ϖ ^ a x`, then `ϖ ^ c Φ ^ d` multiplies `x` by a power of `ϖ` after `r` steps,
with exponent `c r + a d`. As `ϖ ^ c Φ ^ d` is bijective on `M₀`, a multiple of `x` in `M₀` is then
divisible in `M₀` by all powers of `ϖ`, unless this exponent is `0`. But `M₀` is bounded, so
`x = 0`, by Krull's intersection theorem over a Noetherian ring and by Nakayama's lemma over a
field.

In all the results `ϖ` is the image of an element `π` of `A₀`. The results on slopes assume that
`A = A₀[1/π]` and that `σ` fixes `ϖ`. To deduce separatedness or slopes from a model, `π` has to be
in the Jacobson radical of `A₀`; to construct a model, `σ` has to restrict to a surjective
endomorphism of `A₀`.

## Main results

* `LinearMap.IsPureModel.eq_zero_of_forall_zpow_smul_mem` and
  `LinearMap.IsPureModel.eq_zero_of_forall_zpow_smul_mem_of_field`: a pure model is separated for
  the powers of `ϖ`, over a Noetherian ring, or if the ambient module is over a field.
* `LinearMap.IsPureModel.eq_zero_of_iterate_eq_zpow_smul_of_forall_zpow_smul_mem_eq_zero`: if the
  model is separated for the powers of `ϖ`, an eigenvector `Φ ^ r x = ϖ ^ a x` with `c r + a d ≠ 0`
  is `0`. `LinearMap.IsPureModel.eq_zero_of_iterate_eq_zpow_smul` is the case of a Noetherian ring.
* `LinearMap.IsPureModel.eq_of_hasNewtonSlopes`: over a field, the Newton slopes of a module with a
  `(c, d)`-pure model are all `-c / d`.
* `LinearMap.HasNewtonSlopes.exists_isPureModel`: conversely, if there are finitely many Newton
  slopes and all of them are `-c / d`, there is a finitely generated `(c, d)`-pure model.
* `LinearMap.exists_isPureModel_iff_hasNewtonSlopes`: over the fraction field of a complete discrete
  valuation ring with algebraically closed residue field, a finite-dimensional isocrystal has a
  `(c, d)`-pure model if and only if it is isoclinic of slope `-c / d`.

The sign comes from the normalization of Newton slopes, in which `Φ = ϖ σ` has slope `1`. If `σ` is
the Witt vector Frobenius `φ`, Kedlaya and Liu say that a module with a `(c, d)`-pure model has
slope `c / d`. If `σ = φ ^ a`, their slope is `c / (a d)`, because `d` counts iterates of `Φ` here
and they count powers of `φ`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015), §7.3.
-/

public section

open Function Module Submodule

namespace LinearMap

namespace IsPureModel

variable {A₀ A M : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A]
  [AddCommGroup M] [Module A₀ M] [Module A M] [IsScalarTower A₀ A M]
  {σ : A →+* A} {Φ : M →ₛₗ[σ] M} {ϖ : Aˣ} {c : ℤ} {d : ℕ} {M₀ : Submodule A₀ M} {π : A₀}

/-- **A bounded model is separated.** Let `A₀` be Noetherian and let `ϖ` come from an element `π` of
the Jacobson radical of `A₀`. Then a pure model contains no nonzero vector `x` together with all the
`ϖ ^ (-n) • x`. -/
theorem eq_zero_of_forall_zpow_smul_mem [IsNoetherianRing A₀] (h : Φ.IsPureModel ϖ c d M₀)
    (hπ : algebraMap A₀ A π = ϖ) (hπj : π ∈ Ring.jacobson A₀) {x : M}
    (hx : ∀ n : ℕ, ϖ ^ (-n : ℤ) • x ∈ M₀) : x = 0 := by
  obtain ⟨N₀, hN₀, k, hk, -⟩ := h.exists_fg
  have : Module.Finite A₀ N₀ := .of_fg hN₀
  have hmem (n : ℕ) : ϖ ^ k • ϖ ^ (-n : ℤ) • x ∈ N₀ := hk _ (hx n)
  have hy : ϖ ^ k • x ∈ N₀ := by simpa using hmem 0
  suffices (⟨ϖ ^ k • x, hy⟩ : N₀) ∈ (⨅ i : ℕ, Ideal.span {π} ^ i • ⊤ : Submodule A₀ N₀) by
    rw [Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ ((Ideal.span_singleton_le_iff_mem _).2 hπj),
      mem_bot, Subtype.ext_iff] at this
    exact (smul_eq_zero_iff_eq (ϖ ^ k)).1 this
  refine (mem_iInf _).2 fun n ↦ ?_
  have : (⟨ϖ ^ k • x, hy⟩ : N₀) = π ^ n • ⟨_, hmem n⟩ := Subtype.ext <| by
    rw [Submodule.coe_smul,
      ← Units.smul_eq_smul_of_algebraMap_eq (u := ϖ ^ (n : ℤ)) (by simp [hπ]), smul_comm,
      smul_smul (ϖ ^ (n : ℤ)), ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
  rw [this]
  exact smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) n) mem_top

/-- **A separated pure model determines the slopes of the eigenvectors.** Let `A` be the
localization of `A₀` away from `π`, and let `σ` fix the image `ϖ` of `π`. Suppose that the module
has a `(c, d)`-pure model that contains no nonzero vector `x` together with all the `ϖ ^ (-n) • x`.
If `Φ ^ r x = ϖ ^ a • x`, then `x = 0` unless `c * r + a * d = 0`. The ring `A₀` need not be
Noetherian; `eq_zero_of_iterate_eq_zpow_smul` is the case of a Noetherian ring, where the model is
separated if `π` is in the Jacobson radical. -/
theorem eq_zero_of_iterate_eq_zpow_smul_of_forall_zpow_smul_mem_eq_zero
    [IsLocalization.Away π A] (h : Φ.IsPureModel ϖ c d M₀) (hπ : algebraMap A₀ A π = ϖ)
    (hσϖ : σ ϖ = ϖ) (hsep : ∀ x : M, (∀ n : ℕ, ϖ ^ (-n : ℤ) • x ∈ M₀) → x = 0) {r : ℕ} {a : ℤ}
    {x : M} (hx : Φ^[r] x = ϖ ^ a • x) (hne : c * r + a * d ≠ 0) : x = 0 := by
  -- Replace `x` by a multiple in `M₀`.
  wlog hxM : x ∈ M₀ generalizing x
  · obtain ⟨n, hn⟩ := h.exists_pow_smul_mem hπ x
    refine (smul_eq_zero_iff_eq (ϖ ^ n)).1 (this ?_ hn)
    rw [← zpow_natCast, iterate_map_zpow_smul Φ hσϖ, hx, smul_comm]
  set k := c * r + a * d with hk
  -- The twisted Frobenius acts on `x` through the powers of `ϖ ^ k`.
  have hΘ (n : ℕ) (b : ℤ) :
      (ϖ ^ c • Φ^[d])^[r * n] (ϖ ^ b • x) = ϖ ^ (k * n + b) • x := by
    rw [iterate_zpow_smul_iterate Φ hσϖ, Pi.smul_apply, iterate_map_zpow_smul Φ hσϖ,
      show d * (r * n) = r * (d * n) by ring, iterate_mul_apply_eq_units_zpow_smul hσϖ hx,
      smul_smul, smul_smul, ← zpow_add, ← zpow_add]
    congr 2
    push_cast [hk]
    ring
  have hbij (n : ℕ) := h.bijOn.iterate (r * n)
  have hinj (n : ℕ) : Injective (ϖ ^ c • Φ^[d])^[r * n] :=
    ((MulAction.injective (ϖ ^ c)).comp
      ((h.bijective_of_isLocalizationAway hπ hσϖ).injective.iterate d)).iterate _
  have hmem (n : ℕ) : ϖ ^ (-(|k| * n)) • x ∈ M₀ := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have := (hbij n).mapsTo hxM
      rw [← one_smul Aˣ x, ← zpow_zero ϖ, hΘ] at this
      simpa [abs_of_neg hneg] using this
    · obtain ⟨y, hy, hyx⟩ := (hbij n).surjOn hxM
      have : y = ϖ ^ (-(|k| * n)) • x := hinj n <| by
        rw [hyx, hΘ, abs_of_pos hpos, add_neg_cancel, zpow_zero, one_smul]
      exact this ▸ hy
  refine hsep x fun n ↦ ?_
  have hle : n ≤ k.natAbs * n := Nat.le_mul_of_pos_left n (Int.natAbs_pos.2 hne)
  have : ϖ ^ (-n : ℤ) • x = π ^ (k.natAbs * n - n) • ϖ ^ (-(|k| * n)) • x := by
    rw [← Units.smul_eq_smul_of_algebraMap_eq (u := ϖ ^ ((k.natAbs * n - n : ℕ) : ℤ))
      (by simp [hπ]), smul_smul, ← zpow_add]
    congr 2
    push_cast [hle, Int.natCast_natAbs]
    ring
  rw [this]
  exact smul_mem _ _ (hmem n)

/-- **A pure model determines the slopes of the eigenvectors.** Let `A₀` be Noetherian, let `π` be
in its Jacobson radical, let `A` be the localization of `A₀` away from `π`, and let `σ` fix the
image `ϖ` of `π`. If the module has a `(c, d)`-pure model and `Φ ^ r x = ϖ ^ a • x`, then `x = 0`
unless `a / r = -c / d`, that is `c * r + a * d = 0`. For `r = 0` this says that `ϖ ^ a` acts
without nonzero fixed vectors for `a ≠ 0`. -/
theorem eq_zero_of_iterate_eq_zpow_smul [IsNoetherianRing A₀] [IsLocalization.Away π A]
    (h : Φ.IsPureModel ϖ c d M₀) (hπ : algebraMap A₀ A π = ϖ) (hπj : π ∈ Ring.jacobson A₀)
    (hσϖ : σ ϖ = ϖ) {r : ℕ} {a : ℤ} {x : M} (hx : Φ^[r] x = ϖ ^ a • x)
    (hne : c * r + a * d ≠ 0) : x = 0 :=
  h.eq_zero_of_iterate_eq_zpow_smul_of_forall_zpow_smul_mem_eq_zero hπ hσϖ
    (fun _ ↦ h.eq_zero_of_forall_zpow_smul_mem hπ hπj) hx hne

end IsPureModel

section Field

variable {O L V ι : Type*} [CommRing O] [Field L] [Algebra O L] [AddCommGroup V] [Module O V]
  [Module L V] [IsScalarTower O L V] {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {ϖ : Lˣ} {c : ℤ} {d : ℕ}
  {π : O} [IsLocalization.Away π L] {s : ι → ℚ}

/-- **A bounded model over a field is separated.** Let the field `L` be the localization of `O` away
from an element `π` of its Jacobson radical, and let `ϖ` be the image of `π`. Then a pure model
contains no nonzero vector `x` together with all the `ϖ ^ (-n) • x`. The ring `O` need not be
Noetherian. -/
theorem IsPureModel.eq_zero_of_forall_zpow_smul_mem_of_field {M₀ : Submodule O V}
    (h : Φ.IsPureModel ϖ c d M₀) (hπ : algebraMap O L π = ϖ) (hπj : π ∈ Ring.jacobson O) {x : V}
    (hx : ∀ n : ℕ, ϖ ^ (-n : ℤ) • x ∈ M₀) : x = 0 := by
  by_contra hx0
  obtain ⟨N₀, hN₀, k, hk, -⟩ := h.exists_fg
  obtain ⟨g, hg⟩ := Projective.exists_dual_eq_one L hx0
  -- `N₀` contains the line `L x`, so its image under `g` is `L`, which is then finitely generated.
  have htop : N₀.map (g.restrictScalars O) = ⊤ := eq_top_iff.2 fun a _ ↦ by
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj π a
    refine ⟨b • ϖ ^ k • ϖ ^ (-(m + k : ℕ) : ℤ) • x, N₀.smul_mem b (hk _ (hx _)), ?_⟩
    have : ϖ ^ k • ϖ ^ (-(m + k : ℕ) : ℤ) • x = ϖ ^ (-m : ℤ) • x := by
      rw [smul_smul, ← zpow_natCast, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [this, coe_restrictScalars, ← algebraMap_smul L b, map_smul, ← hb, Units.smul_def, map_smul,
      hg, hπ, Units.val_zpow_eq_zpow_val]
    simp
  -- By Nakayama's lemma `L = 0`.
  have hbot := eq_bot_of_le_smul_of_le_jacobson (Ideal.span {π}) (⊤ : Submodule O L)
    (htop ▸ hN₀.map (g.restrictScalars O)) (fun a _ ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 hπj)
  · exact one_ne_zero ((mem_bot O).1 (hbot ▸ mem_top : (1 : L) ∈ (⊥ : Submodule O L)))
  · have : a = π • (↑ϖ⁻¹ * a) := by rw [Algebra.smul_def, hπ, Units.mul_inv_cancel_left]
    rw [this]
    exact smul_mem_smul (Ideal.mem_span_singleton_self π) mem_top

/-- **The Newton slopes of a module with a `(c, d)`-pure model are all `-c / d`**, over a field `L`
that is the localization of a ring `O` away from an element `π` of its Jacobson radical, if `σ`
fixes the image `ϖ` of `π`. -/
theorem IsPureModel.eq_of_hasNewtonSlopes {M₀ : Submodule O V}
    (h : Φ.IsPureModel ϖ c d M₀) (hπ : algebraMap O L π = ϖ) (hπj : π ∈ Ring.jacobson O)
    (hσϖ : σ ϖ = ϖ) (hs : Φ.HasNewtonSlopes ϖ s) (i : ι) : s i = -c / d := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 hs
  have key : c * r + a i * d = 0 := by
    by_contra hne
    exact e.ne_zero i (h.eq_zero_of_iterate_eq_zpow_smul_of_forall_zpow_smul_mem_eq_zero
      hπ hσϖ (fun _ ↦ h.eq_zero_of_forall_zpow_smul_mem_of_field hπ hπj)
      (by rw [he, Units.smul_def, Units.val_zpow_eq_zpow_val]) hne)
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have key' : (c : ℚ) * r + r * s i * d = 0 := by rw [← ha]; exact_mod_cast key
  rw [eq_div_iff hd]
  exact mul_left_cancel₀ hr' (by linear_combination key')

/-- Let the field `L` be the localization of `O` away from `π`, and let `σ` fix the image `ϖ` of `π`
and restrict to a surjective endomorphism of `O`. Then a Frobenius module over `L` with finitely
many Newton slopes, all equal to `-c / d`, has a finitely generated `(c, d)`-pure model over `O`. -/
theorem HasNewtonSlopes.exists_isPureModel [Finite ι] (hs : Φ.HasNewtonSlopes ϖ s)
    (hπ : algebraMap O L π = ϖ) (hσϖ : σ ϖ = ϖ) {σ₀ : O →+* O}
    (hσ : ∀ a, σ (algebraMap O L a) = algebraMap O L (σ₀ a)) (hσ₀ : Surjective σ₀) (hd : 0 < d)
    (hsc : ∀ i, s i = -c / d) : ∃ M₀ : Submodule O V, M₀.FG ∧ Φ.IsPureModel ϖ c d M₀ := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 hs
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcd (i : ι) : c * r + a i * d = 0 := by
    have : (c * r + a i * d : ℚ) = 0 := by rw [ha, hsc]; field_simp; ring
    exact_mod_cast this
  -- `Φ ^ r` is diagonal in the basis `e`, so the lattice spanned by `e` is `(c r, d r)`-pure.
  have h : Φ.IsPureModel ϖ (c * r) (d * r) (span O (Set.range e)) := by
    refine .span_range_basis hσ σ.injective hσ₀ (Nat.mul_pos hd hr) e e rfl fun i ↦ ?_
    rw [mul_comm d, iterate_mul_apply_eq_zpow_smul hσϖ (he i), Units.smul_def,
      Units.val_zpow_eq_zpow_val, smul_smul, ← zpow_add₀ ϖ.ne_zero, hcd, zpow_zero, one_smul]
  obtain ⟨M₁, -, h₁, hfg⟩ := h.exists_of_mul hπ hσϖ hσ hσ₀
  exact ⟨M₁, hfg (fg_span (Set.finite_range e)), h₁⟩

/-- Let the field `L` be the localization of `O` away from an element `π` of its Jacobson radical,
and let `σ` fix the image `ϖ` of `π` and restrict to a surjective endomorphism of `O`. Then a
Frobenius module over `L` with finitely many Newton slopes `s` has a `(c, d)`-pure model over `O` if
and only if every `s i` is `-c / d`. -/
theorem HasNewtonSlopes.exists_isPureModel_iff [Finite ι]
    (hs : Φ.HasNewtonSlopes ϖ s) (hπ : algebraMap O L π = ϖ) (hπj : π ∈ Ring.jacobson O)
    (hσϖ : σ ϖ = ϖ) {σ₀ : O →+* O} (hσ : ∀ a, σ (algebraMap O L a) = algebraMap O L (σ₀ a))
    (hσ₀ : Surjective σ₀) (hd : 0 < d) :
    (∃ M₀ : Submodule O V, Φ.IsPureModel ϖ c d M₀) ↔ ∀ i, s i = -c / d :=
  ⟨fun ⟨_, h⟩ ↦ h.eq_of_hasNewtonSlopes hπ hπj hσϖ hs, fun h ↦
    have ⟨M₀, _, hM₀⟩ := hs.exists_isPureModel hπ hσϖ hσ hσ₀ hd h
    ⟨M₀, hM₀⟩⟩

end Field

section DiscreteValuationRing

open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  {V : Type*} [AddCommGroup V] [Module O V] [Module L V] [IsScalarTower O L V]

/-- **Pure models and isoclinic isocrystals.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p` and fraction field `L`, let `φ` be an
endomorphism of `O` that fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with
`f ≠ 0`, and let `σ` be its extension to `L`. A `σ`-module `V` over `L` has a `(c, d)`-pure model
over `O` if and only if `V` is finite-dimensional and all its Newton slopes are `-c / d`. Neither
finite-dimensionality of `V` nor injectivity of `Φ` is assumed: both conditions imply them. -/
theorem exists_isPureModel_iff_hasNewtonSlopes
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {Φ : V →ₛₗ[σ] V} {ϖ : Lˣ} (hϖ : algebraMap O L π = ϖ) {c : ℤ} {d : ℕ} (hd : 0 < d) :
    (∃ M₀ : Submodule O V, Φ.IsPureModel ϖ c d M₀) ↔
      Φ.HasNewtonSlopes (algebraMap O L π) fun _ : Fin (finrank L V) ↦ (-c / d : ℚ) := by
  have : IsHausdorff (Ideal.span {π}) O := hπ.maximalIdeal_eq ▸ inferInstance
  have := TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hπ.ne_zero L
  have hσϖ : σ ϖ = ϖ := by rw [← hϖ, hσ, hφπ]
  have hσ₀ : Surjective φ :=
    TauCeti.IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ
  have hπj : π ∈ Ring.jacobson O := by
    rw [ringJacobson_eq_maximalIdeal, hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  refine ⟨fun ⟨M₀, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := h.finite
    obtain ⟨s, hs⟩ := exists_hasNewtonSlopes hσ hf hφ hπ hφπ
      (h.bijective_of_isLocalizationAway hϖ hσϖ).injective rfl
    rw [hϖ] at hs ⊢
    convert hs with i
    exact (h.eq_of_hasNewtonSlopes hϖ hπj hσϖ hs i).symm
  · rw [hϖ] at h
    obtain ⟨M₀, -, hM₀⟩ := h.exists_isPureModel hϖ hσϖ hσ hσ₀ hd fun _ ↦ rfl
    exact ⟨M₀, hM₀⟩

end DiscreteValuationRing

end LinearMap
