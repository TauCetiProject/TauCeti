/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Maps between the rings of relative period annuli

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. An `O`-algebra map between rings of bounded
ramified Witt vectors that does not increase the norms of two intervals extends uniquely to a
continuous map of interval rings. This file constructs the following maps in this way.

* *Restriction* `B_[r,s] → B_[r',s']` to a subinterval `[r', s'] ⊆ [r, s]`. It is contractive
  because the Gauss norms are log-convex in the exponent, and its image is dense.
* The *Frobenius* `B_[q r, q s] → B_[r,s]`, with `π ↦ π` and `[a] ↦ [a ^ q]`. It is an isometric
  isomorphism. This is the normalization in which the Frobenius of the period domain multiplies
  exponents by `q` and does not change the value of `π`.
* The map `B_[r,s](A) → B_[r,s](A')` of a contractive map `A → A'` of coefficient algebras.

These maps are functorial and commute with each other. If `(A, A⁺)` is a perfectoid Tate pair, so
that `B_[r,s]` is the ring of functions on a closed annulus of the relative period domain, they are
the restriction maps, the Frobenius and the base change maps of its structure sheaf. That
identification is not proved here.

## Main definitions

* `TauCeti.RamifiedWittVector.intervalRingExtend`: the extension to interval rings of a contractive
  map of bounded vectors.
* `TauCeti.RamifiedWittVector.intervalRingRestrict`: restriction to a subinterval.
* `TauCeti.RamifiedWittVector.intervalRingComm`: the isomorphism of `B_[r,s]` with `B_[s,r]`.
* `TauCeti.RamifiedWittVector.intervalRingFrobenius`,
  `TauCeti.RamifiedWittVector.intervalRingFrobeniusEquiv`: the Frobenius `B_[q r, q s] → B_[r,s]`.
* `TauCeti.RamifiedWittVector.intervalRingMap`: functoriality in the coefficient algebra.

## Main results

* `TauCeti.RamifiedWittVector.norm_intervalRingRestrict_le`,
  `TauCeti.RamifiedWittVector.denseRange_intervalRingRestrict`: restriction is contractive with
  dense image.
* `TauCeti.RamifiedWittVector.norm_eq_max_norm_intervalRingRestrict`: the norm of `B_[r,s]` is the
  maximum of the norms of the restrictions to `[r, a]` and `[b, s]`, for all `a, b ∈ [r, s]`.
* `TauCeti.RamifiedWittVector.intervalRingRestrict_self`,
  `TauCeti.RamifiedWittVector.intervalRingRestrict_intervalRingRestrict`: restriction is
  functorial.
* `TauCeti.RamifiedWittVector.norm_intervalRingFrobenius`: the Frobenius is isometric. It is an
  isomorphism for every `A`, perfect or not, because `F V = π` for the Verschiebung `V`.
* `TauCeti.RamifiedWittVector.algebraMap_self_mul_intervalRingFrobeniusEquiv_symm_algebraMap`: the
  inverse of the Frobenius is `V / π` on bounded vectors.
* `TauCeti.RamifiedWittVector.intervalRingRestrict_intervalRingFrobenius`,
  `TauCeti.RamifiedWittVector.intervalRingMap_intervalRingFrobenius`,
  `TauCeti.RamifiedWittVector.intervalRingMap_intervalRingRestrict`: the three kinds of maps
  commute.
* `TauCeti.RamifiedWittVector.intervalRingComm_intervalRingFrobenius`,
  `TauCeti.RamifiedWittVector.intervalRingMap_intervalRingComm`: the exchange of the exponents
  commutes with the Frobenius and with the maps of coefficient algebras.
* `TauCeti.RamifiedWittVector.intervalRingRestrict_toIntervalRing`,
  `TauCeti.RamifiedWittVector.intervalRingFrobenius_toIntervalRing`,
  `TauCeti.RamifiedWittVector.intervalRingMap_toIntervalRing`: the three kinds of maps on the image
  of `W_π(R)`, for an algebra `R` whose image in `A` lies in `{f ≤ 1}`. For restriction, also with
  `π` inverted (`TauCeti.RamifiedWittVector.intervalRingRestrict_awayToIntervalRing`).
* `TauCeti.RamifiedWittVector.map_intervalRingUniformizer_zpow`,
  `TauCeti.RamifiedWittVector.intervalRingRestrict_intervalRingUniformizer_zpow`: these maps
  preserve the integer powers of `π`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1, Remark 5.1.6 and Lemma 5.2.1.
* The restriction maps of the `p`-typical interval rings over a perfect field are in
  `TauCeti.RingTheory.WittVector.IntervalRing.Subinterval`, whose API this file follows.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "L" => IntervalLocalization hpow hπ hc hr hs
local notation "B" => IntervalRing hpow hπ hc hr hs

/-- Two composites of continuous ring homomorphisms out of `B_[r,s]` agree if they agree on bounded
vectors. All identities between the maps of this file are checked in this way. -/
private theorem apply_apply_eq_of_forall_algebraMap {T T' S G₁ G₂ H₁ H₂ : Type*} [Semiring T]
    [TopologicalSpace T] [Semiring T'] [TopologicalSpace T'] [Semiring S] [TopologicalSpace S]
    [T2Space S] [FunLike G₁ B T] [RingHomClass G₁ B T] [FunLike G₂ T S] [RingHomClass G₂ T S]
    [FunLike H₁ B T'] [RingHomClass H₁ B T'] [FunLike H₂ T' S] [RingHomClass H₂ T' S]
    {g₁ : G₁} {g₂ : G₂} {h₁ : H₁} {h₂ : H₂} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (H : ∀ x, g₂ (g₁ (algebraMap Wᵇ B x)) = h₂ (h₁ (algebraMap Wᵇ B x))) (x : B) :
    g₂ (g₁ x) = h₂ (h₁ x) := by
  have := intervalRing_ringHom_ext hpow hπ hc hr hs (g := (g₂ : T →+* S).comp (g₁ : B →+* T))
    (h := (h₂ : T' →+* S).comp (h₁ : B →+* T')) (hg₂.comp hg₁) (hh₂.comp hh₁) H
  exact congr($this x)

section Uniformizer

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {c' r' s' : ℝ} {hpow' : IsPowMul f'}
  {hπ' : algebraMap O A' π = 0} {hc' : c' ∈ Set.Ioo 0 1} {hr' : 0 < r'} {hs' : 0 < s'}

local notation "B'" => IntervalRing hpow' hπ' hc' hr' hs'

/-- `O`-algebra maps between interval rings preserve the integer powers of the uniformizer. -/
@[simp]
theorem map_intervalRingUniformizer_zpow {G : Type*} [FunLike G B B']
    [AlgHomClass G O B B'] (g : G) (n : ℤ) :
    g ((intervalRingUniformizer hpow hπ hc hr hs ^ n : Bˣ) : B) =
      ((intervalRingUniformizer hpow' hπ' hc' hr' hs' ^ n : B'ˣ) : B') :=
  Units.map_val_zpow (by simpa using AlgHomClass.commutes g π) n

/-- `O`-algebra maps between interval rings preserve the inverses of the integer powers of the
uniformizer. This is the simp-normal form of `map_intervalRingUniformizer_zpow` for negated
exponents. -/
@[simp]
theorem map_intervalRingUniformizer_zpow_inv {G : Type*} [FunLike G B B']
    [AlgHomClass G O B B'] (g : G) (n : ℤ) :
    g (((intervalRingUniformizer hpow hπ hc hr hs ^ n)⁻¹ : Bˣ) : B) =
      (((intervalRingUniformizer hpow' hπ' hc' hr' hs' ^ n)⁻¹ : B'ˣ) : B') := by
  simpa only [zpow_neg] using map_intervalRingUniformizer_zpow hpow hπ hc hr hs g (-n)

/-- `O`-algebra maps between interval rings preserve the inverse of the uniformizer. -/
@[simp]
theorem map_intervalRingUniformizer_inv {G : Type*} [FunLike G B B']
    [AlgHomClass G O B B'] (g : G) :
    g (((intervalRingUniformizer hpow hπ hc hr hs)⁻¹ : Bˣ) : B) =
      (((intervalRingUniformizer hpow' hπ' hc' hr' hs')⁻¹ : B'ˣ) : B') := by
  simpa only [zpow_one] using map_intervalRingUniformizer_zpow_inv hpow hπ hc hr hs g 1

end Uniformizer

/-! ### Extension of contractive maps -/

section Extend

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {r' s' : ℝ} (hpow' : IsPowMul f')
  (hπ' : algebraMap O A' π = 0) (hr' : 0 < r') (hs' : 0 < s')

/-- The bounded ramified Witt vectors over `A'`. -/
local notation "Wᵇ'" => boundedSubalgebra (π := π) (f := f')
  (hpow'.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ')
  (hpow'.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ') hπ'

local notation "L'" => IntervalLocalization hpow' hπ' hc hr' hs'
local notation "B'" => IntervalRing hpow' hπ' hc hr' hs'

/-- A map of bounded vectors sends powers of `π` to powers of `π`. -/
private theorem powers_le_comap_powers (φ : Wᵇ →ₐ[O] Wᵇ') :
    Submonoid.powers (algebraMap O Wᵇ π) ≤
      (Submonoid.powers (algebraMap O Wᵇ' π)).comap (φ : Wᵇ →+* Wᵇ') := by
  simp [Submonoid.powers_le]

/-- The extension of a map of bounded vectors to the bounded vectors with `π` inverted. -/
private noncomputable def localizationExtend (φ : Wᵇ →ₐ[O] Wᵇ') : L →ₐ[O] L' where
  toRingHom := IsLocalization.map L' (φ : Wᵇ →+* Wᵇ') (powers_le_comap_powers hpow hπ hpow' hπ' φ)
  commutes' a := by
    simp [IsScalarTower.algebraMap_apply O Wᵇ L, IsScalarTower.algebraMap_apply O Wᵇ' L']

private theorem localizationExtend_algebraMap (φ : Wᵇ →ₐ[O] Wᵇ') (x : Wᵇ) :
    localizationExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ (algebraMap Wᵇ L x) =
      algebraMap Wᵇ' L' (φ x) :=
  IsLocalization.map_eq (powers_le_comap_powers hpow hπ hpow' hπ' φ) x

/-- The extension of `φ` sends `a / πⁿ` to `φ a / πⁿ`. -/
private theorem localizationExtend_mk' (φ : Wᵇ →ₐ[O] Wᵇ') (a : Wᵇ) (n : ℕ) :
    localizationExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ
        (IsLocalization.mk' L a (⟨algebraMap O Wᵇ π ^ n, n, rfl⟩ : Submonoid.powers _)) =
      IsLocalization.mk' L' (φ a) (⟨algebraMap O Wᵇ' π ^ n, n, rfl⟩ : Submonoid.powers _) :=
  (IsLocalization.map_mk' (powers_le_comap_powers hpow hπ hpow' hπ' φ) a _).trans <| by
    congr 1; ext; simp

variable {hpow hπ hr hs hpow' hπ' hr' hs'}

private theorem norm_localizationExtend_le {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) (x : L) :
    ‖localizationExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ x‖ ≤ ‖x‖ := by
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
  rw [localizationExtend_mk', IntervalLocalization.norm_mk', IntervalLocalization.norm_mk']
  exact div_le_div_of_nonneg_right (hφ a) (pow_pos hc.1 n).le

private theorem continuous_localizationExtend {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) :
    Continuous (localizationExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    simpa using norm_localizationExtend_le hc hφ x

variable (hpow hπ hr hs hpow' hπ' hr' hs')

/-- **Extension of contractive maps to interval rings.** An `O`-algebra map `φ` of bounded ramified
Witt vectors that does not increase the norms for `[r, s]` and `[r', s']` extends to a map
`B_[r,s] → B_[r',s']`. -/
noncomputable def intervalRingExtend (φ : Wᵇ →ₐ[O] Wᵇ')
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) : B →ₐ[O] B' :=
  Completion.mapAlgHom (localizationExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ)
    (continuous_localizationExtend hc hφ)

variable {hpow hπ hc hr hs hpow' hπ' hr' hs'}

/-- On bounded vectors, the extension of `φ` is `φ`. -/
@[simp]
theorem intervalRingExtend_algebraMap {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) (x : Wᵇ) :
    intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ hφ (algebraMap Wᵇ B x) =
      algebraMap Wᵇ' B' (φ x) := by
  rw [intervalRingExtend, Completion.algebraMap_def, Completion.mapAlgHom_coe,
    localizationExtend_algebraMap, Completion.algebraMap_def]

@[fun_prop]
theorem continuous_intervalRingExtend {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) :
    Continuous (intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ hφ) :=
  Completion.continuous_mapAlgHom _ _

/-- The extension of a contractive map is contractive. -/
theorem norm_intervalRingExtend_le {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) (x : B) :
    ‖intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ hφ x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [intervalRingExtend, Completion.mapAlgHom_coe, Completion.norm_coe, Completion.norm_coe]
    exact norm_localizationExtend_le hc hφ x

/-- The extension of an isometric map is isometric. -/
theorem norm_intervalRingExtend {φ : Wᵇ →ₐ[O] Wᵇ'}
    (h : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) =
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A))) (x : B) :
    ‖intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ (fun x ↦ (h x).le) x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [intervalRingExtend, Completion.mapAlgHom_coe, Completion.norm_coe, Completion.norm_coe]
    obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
    rw [localizationExtend_mk', IntervalLocalization.norm_mk', IntervalLocalization.norm_mk', h]

/-- The extension of a map that is surjective up to powers of `π` has dense image. -/
theorem denseRange_intervalRingExtend {φ : Wᵇ →ₐ[O] Wᵇ'}
    (hφ : ∀ x, max (gaussNorm f' c r' (φ x : W A')) (gaussNorm f' c s' (φ x : W A')) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)))
    (h : ∀ y, ∃ (n : ℕ) (x : Wᵇ), φ x = algebraMap O Wᵇ' π ^ n * y) :
    DenseRange (intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr' hs' φ hφ) := by
  refine Completion.denseRange_coe.mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨a', ⟨_, m, rfl⟩, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ' π)) y
  -- If `φ a = πⁿ a'`, then `a / πⁿ⁺ᵐ` is sent to `a' / πᵐ`.
  obtain ⟨n, a, ha⟩ := h a'
  refine ⟨(IsLocalization.mk' L a (⟨algebraMap O Wᵇ π ^ (n + m), n + m, rfl⟩ :
    Submonoid.powers _) : L), ?_⟩
  rw [intervalRingExtend, Completion.mapAlgHom_coe, localizationExtend_mk', ha]
  exact congrArg _ (IsLocalization.mk'_eq_of_eq (by ring))

end Extend

/-! ### Restriction to a subinterval -/

section Restrict

variable {r' s' r'' s'' : ℝ}

include hc hr in
private theorem max_gaussNorm_le (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s) (x : Wᵇ) :
    max (gaussNorm f c r' (x : W A)) (gaussNorm f c s' (x : W A)) ≤
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)) := by
  have hs := ((hr.trans_le h₁).trans_le h₁₂).trans_le h₂
  simpa using gaussSeminormIcc_inclusion_le _ _ hπ hc.1 hc.2.le hr hs h₁ h₁₂ h₂
    (Subalgebra.inclusion (boundedSubalgebra_le_gaussSubalgebraIcc _ _ hπ hc.1 hc.2.le hr hs) x)

/-- **Restriction to a subinterval** `[r', s'] ⊆ [r, s]`: the map `B_[r,s] → B_[r',s']` which is the
identity on bounded vectors. -/
noncomputable def intervalRingRestrict (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s) :
    B →ₐ[Wᵇ] IntervalRing hpow hπ hc (hr.trans_le h₁) ((hr.trans_le h₁).trans_le h₁₂) where
  toRingHom := (intervalRingExtend hpow hπ hc hr hs hpow hπ _ _ (.id O Wᵇ)
    (max_gaussNorm_le hpow hπ hc hr h₁ h₁₂ h₂)).toRingHom
  commutes' := intervalRingExtend_algebraMap _

variable {hpow hπ hc hr hs} (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s)

/-- By definition, restriction is an extension of the identity of the bounded vectors. -/
private theorem coe_intervalRingRestrict :
    ⇑(intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂) =
      intervalRingExtend hpow hπ hc hr hs hpow hπ _ _ (.id O Wᵇ)
        (max_gaussNorm_le hpow hπ hc hr h₁ h₁₂ h₂) :=
  rfl

/-- Restriction to a subinterval is compatible with the maps from `W_π(R)`. -/
@[simp]
theorem intervalRingRestrict_toIntervalRing {R : Type*} [CommRing R] [Algebra O R]
    [Algebra R A] [IsScalarTower O R A] {hR : ∀ a, f (algebraMap R A a) ≤ 1} (x : W R) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (toIntervalRing hpow hπ hc hr hs hR x) =
      toIntervalRing hpow hπ hc _ _ hR x := by
  rw [toIntervalRing_apply, AlgHom.commutes, toIntervalRing_apply]

/-- Restriction to a subinterval is compatible with the maps from `W_π(R)[1 / π]`. -/
@[simp]
theorem intervalRingRestrict_awayToIntervalRing {R : Type*} [CommRing R] [Algebra O R]
    [Algebra R A] [IsScalarTower O R A] {hR : ∀ a, f (algebraMap R A a) ≤ 1}
    (x : Localization.Away (algebraMap O (W R) π)) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (awayToIntervalRing hpow hπ hc hr hs hR x) =
      awayToIntervalRing hpow hπ hc _ _ hR x := by
  have key : ((intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂).restrictScalars O).comp
      (awayToIntervalRing hpow hπ hc hr hs hR) = awayToIntervalRing hpow hπ hc _ _ hR :=
    IsLocalization.algHom_ext (.powers (algebraMap O (W R) π)) <| AlgHom.ext fun x ↦ by
      simp [Algebra.algHom]
  exact DFunLike.congr_fun key x

@[fun_prop]
theorem continuous_intervalRingRestrict :
    Continuous (intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂) := by
  rw [coe_intervalRingRestrict]
  exact continuous_intervalRingExtend _

/-- **Restriction to a subinterval is contractive.** -/
theorem norm_intervalRingRestrict_le (x : B) :
    ‖intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ x‖ ≤ ‖x‖ := by
  rw [coe_intervalRingRestrict]
  exact norm_intervalRingExtend_le _ x

/-- **Restriction to a subinterval has dense image.** -/
theorem denseRange_intervalRingRestrict :
    DenseRange (intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂) := by
  rw [coe_intervalRingRestrict]
  exact denseRange_intervalRingExtend _ fun x ↦ ⟨0, x, by simp⟩

/-- Restriction to a subinterval is the identity on fractions `x / πⁿ` of bounded vectors. -/
@[simp]
theorem intervalRingRestrict_coe_mk' (x : Wᵇ) (m : Submonoid.powers (algebraMap O Wᵇ π)) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (IsLocalization.mk' L x m : L) =
      (IsLocalization.mk' (IntervalLocalization hpow hπ hc (hr.trans_le h₁)
        ((hr.trans_le h₁).trans_le h₁₂)) x m : IntervalLocalization hpow hπ hc _ _) := by
  obtain ⟨_, n, rfl⟩ := m
  simp only [coe_intervalRingRestrict, intervalRingExtend, Completion.mapAlgHom_coe,
    localizationExtend_mk', AlgHom.id_apply]

/-- **The norm of a function on an annulus is the maximum of its norms on two annuli that contain
the two boundary circles.** The two annuli need not cover the larger one; they can be the boundary
circles themselves. -/
theorem norm_eq_max_norm_intervalRingRestrict {a b : ℝ} (hra : r ≤ a) (has : a ≤ s) (hrb : r ≤ b)
    (hbs : b ≤ s) (x : B) :
    ‖x‖ = max ‖intervalRingRestrict hpow hπ hc hr hs le_rfl hra has x‖
      ‖intervalRingRestrict hpow hπ hc hr hs hrb hbs le_rfl x‖ := by
  refine le_antisymm ?_ (max_le (norm_intervalRingRestrict_le ..) (norm_intervalRingRestrict_le ..))
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨x, n, rfl⟩ := IsLocalization.Away.exists_mk'_pow_eq (algebraMap O Wᵇ π) x
    simp only [intervalRingRestrict_coe_mk', Completion.norm_coe, Submonoid.pow_apply,
      IntervalLocalization.norm_mk']
    have := pow_pos hc.1 n
    rw [max_div_div_right this.le]
    exact div_le_div_of_nonneg_right (max_le_max (le_max_left _ _) (le_max_right _ _)) this.le

/-- Restriction to a subinterval preserves the integer powers of `π`. -/
@[simp]
theorem intervalRingRestrict_intervalRingUniformizer_zpow (n : ℤ) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂
        ((intervalRingUniformizer hpow hπ hc hr hs ^ n : Bˣ) : B) =
      ((intervalRingUniformizer hpow hπ hc _ _ ^ n : (IntervalRing hpow hπ hc (hr.trans_le h₁)
        ((hr.trans_le h₁).trans_le h₁₂))ˣ) : IntervalRing hpow hπ hc _ _) :=
  map_intervalRingUniformizer_zpow hpow hπ hc hr hs
    ((intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂).restrictScalars O) n

/-- Restriction to a subinterval preserves the inverses of the integer powers of `π`. This is the
simp-normal form of `intervalRingRestrict_intervalRingUniformizer_zpow` for negated exponents. -/
@[simp]
theorem intervalRingRestrict_intervalRingUniformizer_zpow_inv (n : ℤ) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂
        (((intervalRingUniformizer hpow hπ hc hr hs ^ n)⁻¹ : Bˣ) : B) =
      (((intervalRingUniformizer hpow hπ hc _ _ ^ n)⁻¹ : (IntervalRing hpow hπ hc (hr.trans_le h₁)
        ((hr.trans_le h₁).trans_le h₁₂))ˣ) : IntervalRing hpow hπ hc _ _) :=
  map_intervalRingUniformizer_zpow_inv hpow hπ hc hr hs
    ((intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂).restrictScalars O) n

/-- Restriction to a subinterval preserves the inverse of `π`. -/
@[simp]
theorem intervalRingRestrict_intervalRingUniformizer_inv :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂
        (((intervalRingUniformizer hpow hπ hc hr hs)⁻¹ : Bˣ) : B) =
      (((intervalRingUniformizer hpow hπ hc _ _)⁻¹ : (IntervalRing hpow hπ hc (hr.trans_le h₁)
        ((hr.trans_le h₁).trans_le h₁₂))ˣ) : IntervalRing hpow hπ hc _ _) :=
  map_intervalRingUniformizer_inv hpow hπ hc hr hs
    ((intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂).restrictScalars O)

/-- Restriction of an interval to itself is the identity. -/
@[simp]
theorem intervalRingRestrict_self (h : r ≤ s) :
    intervalRingRestrict hpow hπ hc hr hs le_rfl h le_rfl = AlgHom.id Wᵇ B :=
  AlgHom.toRingHom_injective <| intervalRing_ringHom_ext hpow hπ hc hr hs
    (continuous_intervalRingRestrict le_rfl h le_rfl) continuous_id fun x ↦ by simp

/-- Restricting to a subinterval and then to a smaller one is restricting to the smaller one. -/
@[simp]
theorem intervalRingRestrict_intervalRingRestrict (h₁' : r' ≤ r'') (h₁₂' : r'' ≤ s'')
    (h₂' : s'' ≤ s') (x : B) :
    intervalRingRestrict hpow hπ hc _ _ h₁' h₁₂' h₂'
        (intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ x) =
      intervalRingRestrict hpow hπ hc hr hs (h₁.trans h₁') h₁₂' (h₂'.trans h₂) x :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _ (h₂ := RingHom.id _)
    (continuous_intervalRingRestrict h₁ h₁₂ h₂) (continuous_intervalRingRestrict h₁' h₁₂' h₂')
    (continuous_intervalRingRestrict (h₁.trans h₁') h₁₂' (h₂'.trans h₂)) continuous_id
    (fun x ↦ by simp) x

end Restrict

/-! ### Exchange of the exponents -/

section Comm

/-- The norms of `B_[r,s]` and `B_[s,r]` agree on bounded vectors. -/
private theorem max_gaussNorm_id (x : Wᵇ) :
    max (gaussNorm f c s (AlgHom.id O Wᵇ x : W A)) (gaussNorm f c r (AlgHom.id O Wᵇ x : W A)) =
      max (gaussNorm f c r (x : W A)) (gaussNorm f c s (x : W A)) := by
  rw [AlgHom.id_apply, max_comm]

/-- **The ring `B_[r,s]` is symmetric in `r` and `s`**: the isomorphism `B_[r,s] ≃ B_[s,r]` which is
the identity on bounded vectors. -/
noncomputable def intervalRingComm : B ≃ₐ[O] IntervalRing hpow hπ hc hs hr :=
  let i : B →ₗᵢ[O] IntervalRing hpow hπ hc hs hr :=
    ⟨(intervalRingExtend hpow hπ hc hr hs hpow hπ hs hr (.id O Wᵇ)
      fun x ↦ (max_gaussNorm_id hpow hπ x).le).toLinearMap,
      norm_intervalRingExtend (max_gaussNorm_id hpow hπ)⟩
  .ofBijective (intervalRingExtend hpow hπ hc hr hs hpow hπ hs hr (.id O Wᵇ)
      fun x ↦ (max_gaussNorm_id hpow hπ x).le)
    ⟨i.injective, i.surjective_of_denseRange <| denseRange_intervalRingExtend _ fun x ↦
      ⟨0, x, by simp⟩⟩

variable {hpow hπ hc hr hs}

/-- By definition, the exchange of the exponents is an extension of the identity of the bounded
vectors. -/
private theorem coe_intervalRingComm : ⇑(intervalRingComm hpow hπ hc hr hs) =
    intervalRingExtend hpow hπ hc hr hs hpow hπ hs hr (.id O Wᵇ)
      fun x ↦ (max_gaussNorm_id hpow hπ x).le :=
  rfl

@[simp]
theorem intervalRingComm_algebraMap (x : Wᵇ) :
    intervalRingComm hpow hπ hc hr hs (algebraMap Wᵇ B x) = algebraMap Wᵇ _ x := by
  rw [coe_intervalRingComm, intervalRingExtend_algebraMap, AlgHom.id_apply]

/-- The isomorphism `B_[r,s] ≃ B_[s,r]` is compatible with the maps from `W_π(R)`. -/
@[simp]
theorem intervalRingComm_toIntervalRing {R : Type*} [CommRing R] [Algebra O R]
    [Algebra R A] [IsScalarTower O R A] {hR : ∀ a, f (algebraMap R A a) ≤ 1} (x : W R) :
    intervalRingComm hpow hπ hc hr hs (toIntervalRing hpow hπ hc hr hs hR x) =
      toIntervalRing hpow hπ hc hs hr hR x := by
  rw [toIntervalRing_apply, intervalRingComm_algebraMap, toIntervalRing_apply]

/-- The isomorphism `B_[r,s] ≃ B_[s,r]` is isometric. -/
@[simp]
theorem norm_intervalRingComm (x : B) : ‖intervalRingComm hpow hπ hc hr hs x‖ = ‖x‖ := by
  rw [coe_intervalRingComm, norm_intervalRingExtend (max_gaussNorm_id hpow hπ)]

@[fun_prop]
theorem continuous_intervalRingComm : Continuous (intervalRingComm hpow hπ hc hr hs) :=
  (AddMonoidHomClass.isometry_of_norm _ norm_intervalRingComm).continuous

@[simp]
theorem intervalRingComm_intervalRingComm (x : B) :
    intervalRingComm hpow hπ hc hs hr (intervalRingComm hpow hπ hc hr hs x) = x :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc hr hs (h₁ := AlgEquiv.refl (R := O))
    (h₂ := AlgEquiv.refl (R := O)) continuous_intervalRingComm continuous_intervalRingComm
    continuous_id continuous_id (fun x ↦ by simp) x

@[simp]
theorem intervalRingComm_symm :
    (intervalRingComm hpow hπ hc hr hs).symm = intervalRingComm hpow hπ hc hs hr :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.symm_apply_eq _).2 (intervalRingComm_intervalRingComm x).symm

/-- For equal exponents, the isomorphism `B_[r,r] ≃ B_[r,r]` is the identity. -/
@[simp]
theorem intervalRingComm_self : intervalRingComm hpow hπ hc hr hr = .refl :=
  AlgEquiv.ext <| RingHom.congr_fun <| intervalRing_ringHom_ext hpow hπ hc hr hr
    (g := (intervalRingComm hpow hπ hc hr hr : _ →+* _)) (h := .id _)
    continuous_intervalRingComm continuous_id fun x ↦ by simp

end Comm

/-! ### Frobenius -/

section Frobenius

private theorem max_gaussNorm_boundedFrobenius (x : Wᵇ) :
    max (gaussNorm f c r (boundedFrobenius _ _ hπ x : W A))
        (gaussNorm f c s (boundedFrobenius _ _ hπ x : W A)) =
      max (gaussNorm f c (q * r) (x : W A)) (gaussNorm f c (q * s) (x : W A)) := by
  simp [gaussNorm_frobenius hpow hπ]

/-- **The Frobenius `B_[q r, q s] → B_[r,s]`**, the extension of the Frobenius of bounded ramified
Witt vectors. It fixes `π` and sends `[a]` to `[a ^ q]`, and it carries functions on the annulus
with exponents in `[q r, q s]` to functions on the one with exponents in `[r, s]`. -/
noncomputable def intervalRingFrobenius :
    IntervalRing hpow hπ hc (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
      (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s) →ₐ[O] B :=
  intervalRingExtend hpow hπ hc _ _ hpow hπ hr hs (boundedFrobenius _ _ hπ)
    fun x ↦ (max_gaussNorm_boundedFrobenius hpow hπ x).le

variable {hpow hπ hc hr hs}

/-- On bounded vectors, the Frobenius is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem intervalRingFrobenius_algebraMap (x : Wᵇ) :
    intervalRingFrobenius hpow hπ hc hr hs (algebraMap Wᵇ _ x) =
      algebraMap Wᵇ B (boundedFrobenius _ _ hπ x) :=
  intervalRingExtend_algebraMap _ x

/-- On the image of `W_π(R)`, the Frobenius is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem intervalRingFrobenius_toIntervalRing {R : Type*} [CommRing R] [Algebra O R]
    [Algebra R A] [IsScalarTower O R A] {hR : ∀ a, f (algebraMap R A a) ≤ 1} (x : W R) :
    intervalRingFrobenius hpow hπ hc hr hs (toIntervalRing hpow hπ hc _ _ hR x) =
      toIntervalRing hpow hπ hc hr hs hR (frobenius x) := by
  rw [toIntervalRing_apply, intervalRingFrobenius_algebraMap, toIntervalRing_apply,
    mapBounded_frobenius]

@[fun_prop]
theorem continuous_intervalRingFrobenius :
    Continuous (intervalRingFrobenius hpow hπ hc hr hs) :=
  continuous_intervalRingExtend _

/-- **The Frobenius `B_[q r, q s] → B_[r,s]` is isometric.** -/
@[simp]
theorem norm_intervalRingFrobenius (x : IntervalRing hpow hπ hc
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    ‖intervalRingFrobenius hpow hπ hc hr hs x‖ = ‖x‖ :=
  norm_intervalRingExtend (max_gaussNorm_boundedFrobenius hpow hπ) x

/-- The Frobenius commutes with restriction to subintervals. -/
theorem intervalRingRestrict_intervalRingFrobenius {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) (x : IntervalRing hpow hπ hc
      (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
      (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ (intervalRingFrobenius hpow hπ hc hr hs x) =
      intervalRingFrobenius hpow hπ hc _ _ (intervalRingRestrict hpow hπ hc _ _
        (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h₁₂ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) x) :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _
    continuous_intervalRingFrobenius (continuous_intervalRingRestrict ..)
    (continuous_intervalRingRestrict ..) continuous_intervalRingFrobenius (fun x ↦ by simp) x

/-- The Frobenius commutes with the exchange of the exponents. -/
theorem intervalRingComm_intervalRingFrobenius (x : IntervalRing hpow hπ hc
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    intervalRingComm hpow hπ hc hr hs (intervalRingFrobenius hpow hπ hc hr hs x) =
      intervalRingFrobenius hpow hπ hc hs hr (intervalRingComm hpow hπ hc _ _ x) :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _
    continuous_intervalRingFrobenius continuous_intervalRingComm
    continuous_intervalRingComm continuous_intervalRingFrobenius (fun x ↦ by simp) x

variable (hpow hπ hc hr hs) in
/-- **The Frobenius `B_[q r, q s] → B_[r,s]` is an isomorphism.** The algebra `A` need not be
perfect: the Frobenius of `W(A)` is already surjective after inverting `π`. -/
noncomputable def intervalRingFrobeniusEquiv :
    IntervalRing hpow hπ hc (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
      (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s) ≃ₐ[O] B :=
  .ofBijective (intervalRingFrobenius hpow hπ hc hr hs) <| by
    let i : _ →ₗᵢ[O] B :=
      ⟨(intervalRingFrobenius hpow hπ hc hr hs).toLinearMap, norm_intervalRingFrobenius⟩
    exact ⟨i.injective, i.surjective_of_denseRange <| denseRange_intervalRingExtend _ fun y ↦
      ⟨1, boundedVerschiebung _ _ hπ y, by simp⟩⟩

@[simp]
theorem intervalRingFrobeniusEquiv_apply (x : IntervalRing hpow hπ hc
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    intervalRingFrobeniusEquiv hpow hπ hc hr hs x = intervalRingFrobenius hpow hπ hc hr hs x :=
  (rfl)

@[simp]
theorem intervalRingFrobenius_intervalRingFrobeniusEquiv_symm (x : B) :
    intervalRingFrobenius hpow hπ hc hr hs ((intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm x) =
      x :=
  (intervalRingFrobeniusEquiv hpow hπ hc hr hs).apply_symm_apply x

@[simp]
theorem intervalRingFrobeniusEquiv_symm_intervalRingFrobenius (x : IntervalRing hpow hπ hc
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    (intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm (intervalRingFrobenius hpow hπ hc hr hs x) =
      x :=
  (intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm_apply_apply x

/-- The inverse of the Frobenius is isometric. -/
@[simp]
theorem norm_intervalRingFrobeniusEquiv_symm (x : B) :
    ‖(intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm x‖ = ‖x‖ := by
  rw [← norm_intervalRingFrobenius, intervalRingFrobenius_intervalRingFrobeniusEquiv_symm]

@[fun_prop]
theorem continuous_intervalRingFrobeniusEquiv_symm :
    Continuous (intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm :=
  (AddMonoidHomClass.isometry_of_norm (intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm
    norm_intervalRingFrobeniusEquiv_symm).continuous

/-- On bounded vectors, the inverse of the Frobenius is `V / π` for the Verschiebung `V`. -/
@[simp]
theorem algebraMap_self_mul_intervalRingFrobeniusEquiv_symm_algebraMap (x : Wᵇ) :
    algebraMap O _ π * (intervalRingFrobeniusEquiv hpow hπ hc hr hs).symm (algebraMap Wᵇ B x) =
      algebraMap Wᵇ _ (boundedVerschiebung _ _ hπ x) :=
  (intervalRingFrobeniusEquiv hpow hπ hc hr hs).injective <| by
    simp [← IsScalarTower.algebraMap_apply]

end Frobenius

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} (hpow' : IsPowMul f') (hπ' : algebraMap O A' π = 0)

/-- **Functoriality of the interval ring in the coefficient algebra**: a contractive map `A → A'`
induces a map `B_[r,s](A) → B_[r,s](A')`. -/
noncomputable def intervalRingMap (g : A →ₐ[O] A') (hg : ∀ a, f' (g a) ≤ f a) :
    B →ₐ[O] IntervalRing hpow' hπ' hc hr hs :=
  intervalRingExtend hpow hπ hc hr hs hpow' hπ' hr hs (boundedMap _ _ hπ _ _ hπ' g hg) fun x ↦ by
    have h {ρ : ℝ} (hρ : 0 < ρ) := gaussNorm_le_gaussNorm (hasGaussNorm_of_mem_boundedSubalgebra _ _
      hπ x.property hc.1.le hc.2.le hρ.le) (fun _ ↦ apply_nonneg f' _) hg hc.1.le hρ.le
    simpa using! max_le_max (h hr) (h hs)

variable {hpow hπ hc hr hs hpow' hπ'} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)

/-- On bounded vectors, the induced map is given by `g` on coordinates. -/
@[simp]
theorem intervalRingMap_algebraMap (x : Wᵇ) :
    intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg (algebraMap Wᵇ B x) =
      algebraMap _ (IntervalRing hpow' hπ' hc hr hs) (boundedMap _ _ hπ _ _ hπ' g hg x) :=
  intervalRingExtend_algebraMap _ x

/-- **Functoriality of the map `W_π(R) → B_[r,s]`.** On the image of `W_π(R)`, the map induced by
`g` is the map of ramified Witt vectors induced by a homomorphism `g₀ : R → R'` compatible with
`g`. -/
theorem intervalRingMap_toIntervalRing {R R' : Type*} [CommRing R] [Algebra O R] [Algebra R A]
    [IsScalarTower O R A] [CommRing R'] [Algebra O R'] [Algebra R' A'] [IsScalarTower O R' A']
    {hR : ∀ a, f (algebraMap R A a) ≤ 1} {hR' : ∀ a, f' (algebraMap R' A' a) ≤ 1}
    (g₀ : R →ₐ[O] R') (h : ∀ a, algebraMap R' A' (g₀ a) = g (algebraMap R A a)) (x : W R) :
    intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg (toIntervalRing hpow hπ hc hr hs hR x) =
      toIntervalRing hpow' hπ' hc hr hs hR' (map g₀ x) := by
  rw [toIntervalRing_apply, intervalRingMap_algebraMap, toIntervalRing_apply,
    boundedMap_mapBounded _ hπ hR _ g hg hR' g₀ h]

@[fun_prop]
theorem continuous_intervalRingMap :
    Continuous (intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg) :=
  continuous_intervalRingExtend _

theorem norm_intervalRingMap_le (x : B) :
    ‖intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg x‖ ≤ ‖x‖ :=
  norm_intervalRingExtend_le _ x

omit hg in
/-- If `g` is isometric, so is the induced map of interval rings. -/
theorem norm_intervalRingMap (h : ∀ a, f' (g a) = f a) (x : B) :
    ‖intervalRingMap hpow hπ hc hr hs hpow' hπ' g (fun a ↦ (h a).le) x‖ = ‖x‖ :=
  norm_intervalRingExtend (fun x ↦ by simp [show f' ∘ g = f from funext h]) x

@[simp]
theorem intervalRingMap_id :
    intervalRingMap hpow hπ hc hr hs hpow hπ (.id O A)
      (fun a ↦ (congrArg f (AlgHom.id_apply a)).le) = AlgHom.id O B :=
  AlgHom.toRingHom_injective <| intervalRing_ringHom_ext hpow hπ hc hr hs
    (continuous_intervalRingMap _) continuous_id fun x ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem intervalRingMap_intervalRingMap {A'' : Type*} [CommRing A''] [Algebra O A''] {F'' : Type*}
    [FunLike F'' A'' ℝ] [RingSeminormClass F'' A'' ℝ] {f'' : F''} {hpow'' : IsPowMul f''}
    {hπ'' : algebraMap O A'' π = 0} {g' : A' →ₐ[O] A''} (hg' : ∀ a, f'' (g' a) ≤ f' a) (x : B) :
    intervalRingMap hpow' hπ' hc hr hs hpow'' hπ'' g' hg'
        (intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg x) =
      intervalRingMap hpow hπ hc hr hs hpow'' hπ'' (g'.comp g)
        (fun a ↦ (congrArg f'' (AlgHom.comp_apply g' g a)).trans_le ((hg' _).trans (hg a))) x :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _ (h₂ := RingHom.id _)
    (continuous_intervalRingMap _) (continuous_intervalRingMap _) (continuous_intervalRingMap _)
    continuous_id (fun x ↦ by simp) x

/-- The map induced by a map of coefficient algebras commutes with restriction to subintervals. -/
theorem intervalRingMap_intervalRingRestrict {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) (x : B) :
    intervalRingMap hpow hπ hc _ _ hpow' hπ' g hg
        (intervalRingRestrict hpow hπ hc hr hs h₁ h₁₂ h₂ x) =
      intervalRingRestrict hpow' hπ' hc hr hs h₁ h₁₂ h₂
        (intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg x) :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _
    (continuous_intervalRingRestrict ..) (continuous_intervalRingMap _)
    (continuous_intervalRingMap _) (continuous_intervalRingRestrict ..) (fun x ↦ by simp) x

/-- The map induced by a map of coefficient algebras commutes with the exchange of the
exponents. -/
theorem intervalRingMap_intervalRingComm (x : B) :
    intervalRingMap hpow hπ hc hs hr hpow' hπ' g hg (intervalRingComm hpow hπ hc hr hs x) =
      intervalRingComm hpow' hπ' hc hr hs (intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg x) :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _
    continuous_intervalRingComm (continuous_intervalRingMap _)
    (continuous_intervalRingMap _) continuous_intervalRingComm (fun x ↦ by simp) x

/-- The map induced by a map of coefficient algebras commutes with the Frobenius. -/
theorem intervalRingMap_intervalRingFrobenius (x : IntervalRing hpow hπ hc
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hr : 0 < q * r)
    (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs : 0 < q * s)) :
    intervalRingMap hpow hπ hc hr hs hpow' hπ' g hg (intervalRingFrobenius hpow hπ hc hr hs x) =
      intervalRingFrobenius hpow' hπ' hc hr hs
        (intervalRingMap hpow hπ hc _ _ hpow' hπ' g hg x) :=
  apply_apply_eq_of_forall_algebraMap hpow hπ hc _ _
    continuous_intervalRingFrobenius (continuous_intervalRingMap _)
    (continuous_intervalRingMap _) continuous_intervalRingFrobenius (fun x ↦ by simp) x

end Map

end TauCeti.RamifiedWittVector
