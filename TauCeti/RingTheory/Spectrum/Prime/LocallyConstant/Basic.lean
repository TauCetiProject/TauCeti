/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.Idempotents.Prime
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Fibre idempotents of locally constant functions on a prime spectrum

Let `R` be a commutative ring and `f` a locally constant function on `Spec R`. Each fibre
`f ⁻¹' {a}` is clopen, so by Mathlib's correspondence between clopen subsets of `Spec R` and
idempotents of `R` (`PrimeSpectrum.isIdempotentElemEquivClopens`) it is the basic open set of a
unique idempotent `PrimeSpectrum.fiberIdempotent hf a`. Distinct fibres are disjoint, so these
idempotents are orthogonal, and the fibres cover `Spec R`, so the idempotents of any finite set of
values containing the range of `f` add up to `1`. Such a complete orthogonal family splits every
`R`-module `M` into the pieces `eₐ • M`, one for each value `a`.

The range of a locally constant function on the quasi-compact space `Spec R` is finite
(`IsLocallyConstant.range_finite`), so a finite set of values containing it always exists. The main
example is the rank `Module.rankAtStalk M` of a finite projective module, whose fibre idempotents
split `M` into pieces of constant rank; see
`TauCeti.RingTheory.Spectrum.Prime.Rank.Decomposition`. Fibre idempotents also encode a locally
constant `ZMod ℓ`-valued function as an `ℓ`-th root of unity, and the encoding can be read back
pointwise in residue fields.

The rings `LocallyConstant.fiberRing` are the corresponding clopen factors of the coefficient
ring. They are away localizations at the fibre idempotents, and their spectra map precisely onto
the labelled fibres.

## Main declarations

* `PrimeSpectrum.fiberIdempotent hf a`: the idempotent whose basic open set is `f ⁻¹' {a}`.
* `PrimeSpectrum.eq_fiberIdempotent_iff`: it is the only idempotent with this basic open set.
* `PrimeSpectrum.fiberIdempotent_eq_isIdempotentElemEquivClopens_symm`: compatibility with
  `LocallyConstant.fiberClopens`.
* `PrimeSpectrum.map_fiberIdempotent_comap`: naturality of fibre idempotents under ring
  homomorphisms.
* `PrimeSpectrum.mem_basicOpen_fiberIdempotent`, `PrimeSpectrum.fiberIdempotent_mem_iff`: a prime
  `p` lies in its basic open set exactly when `f p = a`, and contains it exactly when `f p ≠ a`.
* `PrimeSpectrum.fiberIdempotent_eq_zero_iff`, `PrimeSpectrum.fiberIdempotent_eq_one_iff`: it
  vanishes exactly off the range of `f`, and is `1` exactly when `f` is constantly `a`.
* `PrimeSpectrum.map_fiberIdempotent_eq_ite`: its image under a map to a domain is `1` or `0`.
* `PrimeSpectrum.completeOrthogonalIdempotents_fiberIdempotent`: the fibre idempotents of a finite
  set of values containing the range of `f` form a complete orthogonal family.
* `PrimeSpectrum.span_range_fiberIdempotent`: all fibre idempotents generate the unit ideal.
* `PrimeSpectrum.isInternal_smul_top_fiberIdempotent`: the resulting decomposition
  `M = ⨁ₐ eₐ • M` of an arbitrary `R`-module.
* `PrimeSpectrum.projective_smul_top_fiberIdempotent`: each piece `eₐ • M` of a projective module
  is projective.
* `PrimeSpectrum.algebraMap_atPrime_fiberIdempotent`,
  `PrimeSpectrum.algebraMap_atPrime_sum_mul_fiberIdempotent`: evaluating a fibre idempotent and a
  fibre-idempotent combination in any localization at `p`.
* `PrimeSpectrum.algebraMap_residueField_fiberIdempotent`: evaluating a fibre idempotent in the
  residue field at `p` yields `1` on the matching fibre and `0` elsewhere.
* `PrimeSpectrum.algebraMap_residueField_sum_mul_fiberIdempotent`,
  `PrimeSpectrum.sum_mul_fiberIdempotent_pow_eq_one`: evaluating a fibre-idempotent combination in
  the residue field at `p` recovers the `f p`-th coefficient, and when every coefficient is an
  `ℓ`-th root of unity so is the combination.
* `PrimeSpectrum.exists_locallyConstant_sub_pow_mem_of_pow_eq_one`: when `ℓ` is a unit in an
  `R`-algebra `S`, any `ℓ`-th root of unity in `S` agrees locally constantly on `Spec S` with
  powers of a cyclotomic root `ζ ∈ R`.

## Provenance

`PrimeSpectrum.exists_locallyConstant_sub_pow_mem_of_pow_eq_one` is adapted from the locally
constant root-of-unity exponent step in `New.Variety.exists_eq_locConstSpec_map_sub_map` in
`src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* The Stacks Project, Tag 00EE, *Idempotents and clopen subsets of the spectrum*.
-/

public section

open scoped Pointwise

open TopologicalSpace

namespace PrimeSpectrum

variable {R : Type*} [CommRing R] {α : Type*} {f : PrimeSpectrum R → α}

/-- The **fibre idempotent** of a locally constant function `f` on `Spec R` at a value `a`: the
idempotent of `R` whose basic open set is the clopen fibre `f ⁻¹' {a}`. -/
noncomputable def fiberIdempotent (hf : IsLocallyConstant f) (a : α) : R :=
  (isIdempotentElemEquivClopens.symm ⟨f ⁻¹' {a}, hf.isClopen_fiber a⟩ :
    {e : R // IsIdempotentElem e}).val

variable (hf : IsLocallyConstant f)

/-- The fibre idempotent is idempotent. -/
theorem isIdempotentElem_fiberIdempotent (a : α) : IsIdempotentElem (fiberIdempotent hf a) :=
  (isIdempotentElemEquivClopens.symm ⟨f ⁻¹' {a}, hf.isClopen_fiber a⟩).property

/-- The basic open set of the fibre idempotent at `a` is the fibre of `f` over `a`. -/
theorem coe_basicOpen_fiberIdempotent (a : α) :
    (basicOpen (fiberIdempotent hf a) : Set (PrimeSpectrum R)) = f ⁻¹' {a} :=
  congrArg SetLike.coe (basicOpen_isIdempotentElemEquivClopens_symm _)

/-- A prime lies in the basic open set of the fibre idempotent at `a` exactly when `f` takes the
value `a` there. -/
theorem mem_basicOpen_fiberIdempotent {a : α} {p : PrimeSpectrum R} :
    p ∈ basicOpen (fiberIdempotent hf a) ↔ f p = a :=
  Set.ext_iff.1 (coe_basicOpen_fiberIdempotent hf a) p

/-- A prime contains the fibre idempotent at `a` exactly when `f` does not take the value `a`
there. -/
@[simp]
theorem fiberIdempotent_mem_iff {a : α} {p : PrimeSpectrum R} :
    fiberIdempotent hf a ∈ p.asIdeal ↔ f p ≠ a := by
  simpa using (mem_basicOpen_fiberIdempotent hf (a := a) (p := p)).not

/-- **Characterization of the fibre idempotent**: an idempotent equals the fibre idempotent at `a`
exactly when its basic open set is the fibre of `f` over `a`. -/
theorem eq_fiberIdempotent_iff {e : R} (he : IsIdempotentElem e) {a : α} :
    e = fiberIdempotent hf a ↔ (basicOpen e : Set (PrimeSpectrum R)) = f ⁻¹' {a} := by
  refine ⟨fun h ↦ h ▸ coe_basicOpen_fiberIdempotent hf a, fun h ↦ ?_⟩
  have := isIdempotentElemEquivClopens.injective (a₁ := ⟨e, he⟩)
    (a₂ := ⟨_, isIdempotentElem_fiberIdempotent hf a⟩)
    (Clopens.ext (by
      rw [coe_isIdempotentElemEquivClopens_apply, coe_isIdempotentElemEquivClopens_apply,
        coe_basicOpen_fiberIdempotent, h]))
  exact congrArg Subtype.val this

/-- For a bundled locally constant function `g` on `Spec R`, the fibre idempotent at `a` equals
the idempotent attached to the clopen fibre `g.fiberClopens a`. -/
theorem fiberIdempotent_eq_isIdempotentElemEquivClopens_symm
    (g : LocallyConstant (PrimeSpectrum R) α) (a : α) :
    fiberIdempotent g.isLocallyConstant a =
      (isIdempotentElemEquivClopens.symm (g.fiberClopens a)).val :=
  ((eq_fiberIdempotent_iff g.isLocallyConstant
    (isIdempotentElemEquivClopens.symm (g.fiberClopens a)).prop).2
    ((congrArg SetLike.coe (basicOpen_isIdempotentElemEquivClopens_symm _)).trans
      (LocallyConstant.coe_fiberClopens g a))).symm

/-- Pushing a fibre idempotent forward along a ring homomorphism `φ : R →+* S` yields the
corresponding fibre idempotent of the pulled-back locally constant function on `Spec S`. -/
theorem map_fiberIdempotent_comap {S : Type*} [CommRing S] (φ : R →+* S)
    (g : LocallyConstant (PrimeSpectrum R) α) (a : α) :
    φ (fiberIdempotent g.isLocallyConstant a) =
      fiberIdempotent (g.comap ⟨comap φ, continuous_comap φ⟩).isLocallyConstant a := by
  rw [eq_fiberIdempotent_iff _ ((isIdempotentElem_fiberIdempotent g.isLocallyConstant a).map φ)]
  ext q
  simp only [SetLike.mem_coe, mem_basicOpen, Set.mem_preimage, Set.mem_singleton_iff]
  rw [← Ideal.mem_comap (f := φ), ← comap_asIdeal, fiberIdempotent_mem_iff, not_not]
  rfl

/-- The fibre idempotent at `a` vanishes exactly when `a` is not a value of `f`. -/
@[simp]
theorem fiberIdempotent_eq_zero_iff {a : α} : fiberIdempotent hf a = 0 ↔ a ∉ Set.range f := by
  simp [← basicOpen_eq_bot_iff_of_isIdempotentElem (isIdempotentElem_fiberIdempotent hf a),
    SetLike.ext_iff]

/-- The fibre idempotent at `a` is `1` exactly when `f` is constantly `a`. -/
@[simp]
theorem fiberIdempotent_eq_one_iff {a : α} : fiberIdempotent hf a = 1 ↔ ∀ p, f p = a := by
  rw [eq_comm, eq_fiberIdempotent_iff hf .one]
  simp [Set.ext_iff]

/-- A ring homomorphism `φ` to a domain sends the fibre idempotent at `a` to `1` if `f` takes the
value `a` at the kernel of `φ`, and to `0` otherwise. -/
theorem map_fiberIdempotent_eq_ite {S : Type*} [CommRing S] [IsDomain S] (φ : R →+* S) (a : α)
    [Decidable (f (comap φ ⊥) = a)] :
    φ (fiberIdempotent hf a) = if f (comap φ ⊥) = a then 1 else 0 := by
  have h : φ (fiberIdempotent hf a) = 0 ↔ f (comap φ ⊥) ≠ a := by
    simpa using fiberIdempotent_mem_iff hf (p := comap φ ⊥) (a := a)
  split_ifs with ha
  · exact (IsIdempotentElem.iff_eq_zero_or_one.mp
      ((isIdempotentElem_fiberIdempotent hf a).map φ)).resolve_left fun h0 ↦ h.mp h0 ha
  · exact h.mpr ha

/-- Fibre idempotents at distinct values are orthogonal. -/
theorem fiberIdempotent_mul_fiberIdempotent_of_ne {a b : α} (hab : a ≠ b) :
    fiberIdempotent hf a * fiberIdempotent hf b = 0 := by
  refine (basicOpen_eq_bot_iff_of_isIdempotentElem
    ((isIdempotentElem_fiberIdempotent hf a).mul (isIdempotentElem_fiberIdempotent hf b))).1
    (eq_bot_iff.2 fun p hp ↦ hab ?_)
  simp only [basicOpen_mul, Opens.mem_inf, mem_basicOpen_fiberIdempotent] at hp
  exact hp.1.symm.trans hp.2

/-- **The fibre idempotents form a complete orthogonal family**: over a finite set `s` of values
containing the range of `f`, the fibre idempotents are orthogonal and add up to `1`. -/
theorem completeOrthogonalIdempotents_fiberIdempotent {s : Finset α}
    (hs : Set.range f ⊆ s) :
    CompleteOrthogonalIdempotents fun a : s ↦ fiberIdempotent hf a := by
  classical
  have ho : OrthogonalIdempotents fun a : s ↦ fiberIdempotent hf a :=
    ⟨fun a ↦ isIdempotentElem_fiberIdempotent hf a,
      fun a b hab ↦ fiberIdempotent_mul_fiberIdempotent_of_ne hf (Subtype.coe_injective.ne hab)⟩
  refine ⟨ho, (sub_eq_zero.1 ((basicOpen_eq_bot_iff_of_isIdempotentElem
    ho.isIdempotentElem_sum.one_sub).1 (eq_bot_iff.2 fun p hp ↦ (hp ?_).elim))).symm⟩
  -- At a prime `p`, the term at the value `f p` is `1` modulo `p` and every other term lies in `p`.
  let b : s := ⟨f p, hs ⟨p, rfl⟩⟩
  have hb' : 1 - fiberIdempotent hf (f p) ∈ p.asIdeal :=
    (isIdempotentElem_fiberIdempotent hf (f p)).one_sub_mem_iff_notMem.2 (by simp)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), sub_add_eq_sub_sub]
  refine p.asIdeal.sub_mem hb' (p.asIdeal.sum_mem fun a ha ↦ ?_)
  rw [fiberIdempotent_mem_iff]
  exact fun h ↦ Finset.ne_of_mem_erase ha (Subtype.ext h.symm)

/-- The fibre idempotents of a locally constant function generate the unit ideal, with no
finiteness assumption on its values. -/
theorem span_range_fiberIdempotent : Ideal.span (Set.range (fiberIdempotent hf)) = ⊤ := by
  rw [← zeroLocus_empty_iff_eq_top, zeroLocus_span, Set.eq_empty_iff_forall_notMem]
  exact fun p hp ↦ (fiberIdempotent_mem_iff hf).mp (hp ⟨f p, rfl⟩) rfl

/-- **Decomposition of a module along the fibres of a locally constant function**: over a finite
set `s` of values containing the range of `f`, every `R`-module `M` is the internal direct sum of
the pieces `eₐ • M` cut out by the fibre idempotents. The component of `x` at `a` is `eₐ • x`
(`TauCeti.coe_ofBijective_coeLinearMap_symm_apply_smul_top`). -/
theorem isInternal_smul_top_fiberIdempotent [DecidableEq α] (M : Type*) [AddCommMonoid M]
    [Module R M] {s : Finset α} (hs : Set.range f ⊆ s) :
    DirectSum.IsInternal fun a : s ↦ fiberIdempotent hf a • (⊤ : Submodule R M) :=
  TauCeti.isInternal_smul_top (completeOrthogonalIdempotents_fiberIdempotent hf hs)

/-- In any localization `L` of `R` at a prime `p`, `fiberIdempotent hf c` maps to `1` if `f p = c`
and `0` otherwise. -/
theorem algebraMap_atPrime_fiberIdempotent (c : α) (p : PrimeSpectrum R) {L : Type*}
    [CommRing L] [Algebra R L] [IsLocalization.AtPrime L p.asIdeal] [Decidable (f p = c)] :
    algebraMap R L (fiberIdempotent hf c) = if f p = c then 1 else 0 := by
  have he := isIdempotentElem_fiberIdempotent hf c
  have hmul : algebraMap R L (fiberIdempotent hf c) *
      (1 - algebraMap R L (fiberIdempotent hf c)) = 0 :=
    (he.map (algebraMap R L)).mul_one_sub_self
  split_ifs with h
  · have hmem : fiberIdempotent hf c ∈ p.asIdeal.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, fiberIdempotent_mem_iff]; exact not_not.mpr h
    exact (sub_eq_zero.mp ((IsLocalization.map_units L ⟨_, hmem⟩).mul_right_eq_zero.mp hmul)).symm
  · have hmem : 1 - fiberIdempotent hf c ∈ p.asIdeal.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, he.one_sub_mem_iff_notMem, not_not, fiberIdempotent_mem_iff]
      exact h
    exact (by simpa only [map_sub, map_one] using
      IsLocalization.map_units L ⟨_, hmem⟩ : IsUnit (1 - algebraMap R L _)).mul_left_eq_zero.mp hmul

/-- Evaluating `∑ a ∈ s, g a * fiberIdempotent hf a` in any localization `L` at `p` recovers
`algebraMap R L (g (f p))`, whenever `f p ∈ s`. -/
theorem algebraMap_atPrime_sum_mul_fiberIdempotent {s : Finset α} (g : α → R)
    (p : PrimeSpectrum R) (hs : f p ∈ s) {L : Type*} [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L p.asIdeal] :
    algebraMap R L (∑ a ∈ s, g a * fiberIdempotent hf a) = algebraMap R L (g (f p)) := by
  classical
  simp [map_sum, map_mul, algebraMap_atPrime_fiberIdempotent hf _ p, hs]

/-- Evaluating a fibre idempotent `fiberIdempotent hf c` in the residue field at `p` yields `1` if
`f p = c` and `0` otherwise. -/
@[simp]
theorem algebraMap_residueField_fiberIdempotent (c : α) (p : PrimeSpectrum R)
    [Decidable (f p = c)] :
    algebraMap R p.asIdeal.ResidueField (fiberIdempotent hf c) = if f p = c then 1 else 0 := by
  rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p.asIdeal) p.asIdeal.ResidueField,
    algebraMap_atPrime_fiberIdempotent hf c p]
  split_ifs <;> simp

/-- Evaluating a fibre-idempotent combination `∑ a, g a * fiberIdempotent hf a` in the residue
field at `p` recovers `algebraMap R p.asIdeal.ResidueField (g (f p))`. -/
theorem algebraMap_residueField_sum_mul_fiberIdempotent [Fintype α] (g : α → R)
    (p : PrimeSpectrum R) :
    algebraMap R p.asIdeal.ResidueField (∑ a : α, g a * fiberIdempotent hf a) =
      algebraMap R p.asIdeal.ResidueField (g (f p)) := by
  rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p.asIdeal) p.asIdeal.ResidueField,
    algebraMap_atPrime_sum_mul_fiberIdempotent hf g p (Finset.mem_univ _),
    ← IsScalarTower.algebraMap_apply]

/-- If every coefficient `g a` satisfies `g a ^ ℓ = 1`, then the fibre-idempotent combination
`∑ a, g a * fiberIdempotent hf a` also satisfies `(∑ a, g a * fiberIdempotent hf a) ^ ℓ = 1`. -/
theorem sum_mul_fiberIdempotent_pow_eq_one [Fintype α] (g : α → R) {ℓ : ℕ}
    (hg : ∀ a : α, g a ^ ℓ = 1) :
    (∑ a : α, g a * fiberIdempotent hf a) ^ ℓ = 1 := by
  classical
  have h_orth := completeOrthogonalIdempotents_fiberIdempotent hf (s := Finset.univ) (by simp)
  have hpow := h_orth.sum_mul_pow (fun a : (Finset.univ : Finset α) ↦ g a.val) ℓ
  simpa [hg] using hpow.trans (by simpa [hg] using h_orth.complete)

/-- For an `R`-algebra `S` where `ℓ` is a unit in `S` and `ζ : R` is a root of the `ℓ`-th
cyclotomic polynomial, any `ℓ`-th root of unity `y : S` agrees locally constantly on `Spec S` with
powers of `algebraMap R S ζ`, with exponents strictly less than `ℓ`. -/
theorem exists_locallyConstant_sub_pow_mem_of_pow_eq_one {S : Type*} [CommRing S] [Algebra R S]
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : S)) {ζ : R} (hζ : (Polynomial.cyclotomic ℓ R).IsRoot ζ)
    {y : S} (hy : y ^ ℓ = 1) :
    ∃ e : LocallyConstant (PrimeSpectrum S) ℕ,
      (∀ p : PrimeSpectrum S, e p < ℓ) ∧
      ∀ p : PrimeSpectrum S, y - algebraMap R S ζ ^ e p ∈ p.asIdeal := by
  by_cases hS : Subsingleton S
  · have hbot (p : PrimeSpectrum S) : False := p.isPrime.ne_top (Subsingleton.elim _ _)
    exact ⟨LocallyConstant.const _ 0, fun p ↦ (hbot p).elim, fun p ↦ (hbot p).elim⟩
  have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hS
  have : NeZero ℓ := ⟨fun h ↦ by simpa [h] using hℓ.ne_zero⟩
  have h_prim (p : PrimeSpectrum S) : IsPrimitiveRoot (algebraMap R (S ⧸ p.asIdeal) ζ) ℓ := by
    have : NeZero (ℓ : S ⧸ p.asIdeal) :=
      ⟨by simpa using (hℓ.map (Ideal.Quotient.mk p.asIdeal)).ne_zero⟩
    exact Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hζ _
  have h_exists (p : PrimeSpectrum S) :
      ∃ i < ℓ, algebraMap R (S ⧸ p.asIdeal) ζ ^ i = Ideal.Quotient.mk p.asIdeal y :=
    (h_prim p).eq_pow_of_pow_eq_one (by rw [← map_pow, hy, map_one])
  choose e h_lt he using h_exists
  refine ⟨⟨e, fun s ↦ ?_⟩, h_lt, fun p ↦ Ideal.Quotient.eq.mp (he p).symm⟩
  have h_eq : e ⁻¹' s =
      ⋂ i ∈ sᶜ ∩ Set.Iio ℓ, (basicOpen (y - algebraMap R S ζ ^ i) : Set _) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iio,
      SetLike.mem_coe, mem_basicOpen, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← he, map_pow,
      Ideal.Quotient.mk_algebraMap]
    refine ⟨fun hp i hi hpow ↦ hi.1 ?_, fun h ↦ by_contra fun hnot ↦ h (e p) ⟨hnot, h_lt p⟩ rfl⟩
    have h_eq_i : e p = i := (h_prim p).pow_inj (h_lt p) hi.2 hpow
    rwa [← h_eq_i]
  rw [h_eq]
  exact ((Set.finite_Iio ℓ).subset Set.inter_subset_right).isOpen_biInter fun i _ ↦
    (basicOpen _).isOpen

variable {hf} in
/-- Each piece `eₐ • M` cut out by a fibre idempotent of a projective module is projective: it is
a direct summand of `M`. -/
instance projective_smul_top_fiberIdempotent {M : Type*} [AddCommMonoid M] [Module R M]
    [Module.Projective R M] {a : α} :
    Module.Projective R ↥(fiberIdempotent hf a • (⊤ : Submodule R M)) :=
  (isIdempotentElem_fiberIdempotent hf a).projective_smul_top

/-- For a finite complete orthogonal family of idempotents `e : ι → R`, every prime ideal omits
some `e i`. -/
theorem exists_notMem_of_completeOrthogonalIdempotents {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (p : PrimeSpectrum R) : ∃ i : ι, e i ∉ p.asIdeal := by
  by_contra hall
  push Not at hall
  exact p.isPrime.one_notMem (he.complete ▸ p.asIdeal.sum_mem fun i _ ↦ hall i)

private theorem choose_eq_iff_mem_basicOpen {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (p : PrimeSpectrum R) (i : ι) :
    (exists_notMem_of_completeOrthogonalIdempotents he p).choose = i ↔ p ∈ basicOpen (e i) := by
  have hspec := (exists_notMem_of_completeOrthogonalIdempotents he p).choose_spec
  exact ⟨fun h ↦ h ▸ hspec, fun hi ↦ by_contra fun hne ↦
    (p.isPrime.mem_or_mem (he.ortho hne ▸ p.asIdeal.zero_mem)).elim hspec hi⟩

/-- A finite complete orthogonal family of idempotents `e : ι → R` induces a locally constant
function `PrimeSpectrum R → ι` sending `p` to the unique index `i` with `e i ∉ p.asIdeal`. -/
noncomputable def ofCompleteOrthogonalIdempotents {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) : LocallyConstant (PrimeSpectrum R) ι where
  toFun p := (exists_notMem_of_completeOrthogonalIdempotents he p).choose
  isLocallyConstant := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun i ↦ ?_
    convert (basicOpen (e i)).isOpen using 1
    ext p
    exact choose_eq_iff_mem_basicOpen he p i

/-- The locally constant function induced by a complete orthogonal family of idempotents `e` takes
value `i` at `p` iff `p ∈ basicOpen (e i)` (equivalently `e i ∉ p.asIdeal`). -/
@[simp]
theorem ofCompleteOrthogonalIdempotents_apply_eq_iff {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (p : PrimeSpectrum R) (i : ι) :
    ofCompleteOrthogonalIdempotents he p = i ↔ p ∈ basicOpen (e i) :=
  choose_eq_iff_mem_basicOpen he p i

end PrimeSpectrum

namespace LocallyConstant

variable {R : Type*} [CommRing R] {α : Type*} (f : LocallyConstant (PrimeSpectrum R) α)

/-- The coefficient ring of the clopen fibre of `f` over `a`. -/
noncomputable abbrev fiberRing (a : α) :=
  R ⧸ Ideal.span {1 - PrimeSpectrum.fiberIdempotent f.isLocallyConstant a}

/-- A fibre ring is the localization at the corresponding fibre idempotent. -/
noncomputable instance (a : α) :
    IsLocalization.Away (PrimeSpectrum.fiberIdempotent f.isLocallyConstant a) (f.fiberRing a) :=
  IsLocalization.Away.quotient_of_isIdempotentElem
    (PrimeSpectrum.isIdempotentElem_fiberIdempotent f.isLocallyConstant a)

/-- The spectrum of a fibre ring maps onto precisely the corresponding fibre. -/
theorem range_comap_fiberRing (a : α) :
    Set.range (PrimeSpectrum.comap (algebraMap R (f.fiberRing a))) = f ⁻¹' {a} := by
  rw [PrimeSpectrum.localization_away_comap_range (f.fiberRing a)
    (PrimeSpectrum.fiberIdempotent f.isLocallyConstant a),
    PrimeSpectrum.coe_basicOpen_fiberIdempotent]
  simp only [toFun_eq_coe]

end LocallyConstant
