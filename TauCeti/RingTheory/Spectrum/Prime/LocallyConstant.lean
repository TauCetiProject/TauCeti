/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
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
* `PrimeSpectrum.completeOrthogonalIdempotents_fiberIdempotent`: the fibre idempotents of a finite
  set of values containing the range of `f` form a complete orthogonal family.
* `PrimeSpectrum.isInternal_smul_top_fiberIdempotent`: the resulting decomposition
  `M = ⨁ₐ eₐ • M` of an arbitrary `R`-module.
* `PrimeSpectrum.projective_smul_top_fiberIdempotent`: each piece `eₐ • M` of a projective module
  is projective.
* `PrimeSpectrum.algebraMap_residueField_sum_mul_fiberIdempotent`: evaluating a fibre-idempotent
  combination in the residue field at `p` recovers the `v p`-th coefficient.
* `PrimeSpectrum.exists_locallyConstant_sub_pow_mem_of_pow_eq_one`: any `ℓ`-th root of unity in an
  `R`-algebra agrees locally constantly on `Spec` with powers of a cyclotomic root `ζ`.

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

/-- **Decomposition of a module along the fibres of a locally constant function**: over a finite
set `s` of values containing the range of `f`, every `R`-module `M` is the internal direct sum of
the pieces `eₐ • M` cut out by the fibre idempotents. The component of `x` at `a` is `eₐ • x`
(`TauCeti.coe_ofBijective_coeLinearMap_symm_apply_smul_top`). -/
theorem isInternal_smul_top_fiberIdempotent [DecidableEq α] (M : Type*) [AddCommMonoid M]
    [Module R M] {s : Finset α} (hs : Set.range f ⊆ s) :
    DirectSum.IsInternal fun a : s ↦ fiberIdempotent hf a • (⊤ : Submodule R M) :=
  TauCeti.isInternal_smul_top (completeOrthogonalIdempotents_fiberIdempotent hf hs)

/-- Evaluating a sum weighted by the fiber idempotents of `v` in the residue field at `p` picks out
the `v p`-th coefficient. -/
theorem algebraMap_residueField_sum_mul_fiberIdempotent {ι : Type*} [Fintype ι]
    (v : LocallyConstant (PrimeSpectrum R) ι) (g : ι → R) (p : PrimeSpectrum R) :
    algebraMap R p.asIdeal.ResidueField
      (∑ c : ι, g c * fiberIdempotent v.isLocallyConstant c) =
      algebraMap R p.asIdeal.ResidueField (g (v p)) := by
  classical
  have hmem := (completeOrthogonalIdempotents_fiberIdempotent v.isLocallyConstant
    (s := Finset.univ) (by simp)).sum_mul_sub_mem_of_notMem (p := p.asIdeal)
    (fun c : Finset.univ ↦ g c) (j := ⟨v p, Finset.mem_univ _⟩)
    (by rw [fiberIdempotent_mem_iff]; exact not_not.mpr rfl)
  rw [← sub_eq_zero, ← map_sub, p.asIdeal.algebraMap_residueField_eq_zero]
  simpa using hmem

/-- For an `R`-algebra `S` where `ℓ` is a unit in `R` and `ζ : R` is a root of the `ℓ`-th
cyclotomic polynomial, any `ℓ`-th root of unity `y : S` agrees locally constantly on `Spec S` with
powers of `algebraMap R S ζ`. -/
theorem exists_locallyConstant_sub_pow_mem_of_pow_eq_one {ℓ : ℕ} [NeZero ℓ]
    (hℓ : IsUnit (ℓ : R)) {ζ : R} (hζ : (Polynomial.cyclotomic ℓ R).IsRoot ζ)
    {S : Type*} [CommRing S] [Algebra R S] {y : S} (hy : y ^ ℓ = 1) :
    ∃ e : LocallyConstant (PrimeSpectrum S) ℕ, ∀ p : PrimeSpectrum S,
      y - algebraMap R S ζ ^ e p ∈ p.asIdeal := by
  have h_prim (p : PrimeSpectrum S) : IsPrimitiveRoot (algebraMap R (S ⧸ p.asIdeal) ζ) ℓ := by
    have : NeZero (ℓ : S ⧸ p.asIdeal) :=
      ⟨by simpa using (hℓ.map (algebraMap R (S ⧸ p.asIdeal))).ne_zero⟩
    exact Polynomial.isPrimitiveRoot_map_of_isRoot_cyclotomic hζ _
  have h_exists (p : PrimeSpectrum S) :
      ∃ i < ℓ, algebraMap R (S ⧸ p.asIdeal) ζ ^ i = Ideal.Quotient.mk p.asIdeal y :=
    (h_prim p).eq_pow_of_pow_eq_one (by rw [← map_pow, hy, map_one])
  choose e h_lt he using h_exists
  refine ⟨⟨e, fun s ↦ ?_⟩, fun p ↦ Ideal.Quotient.eq.mp (he p).symm⟩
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

/-- If `mk J x - algebraMap A (R' ⧸ J) ζ ^ m` lies in `p.comap (quotientMap J K)`, then the
residue-field image of `algebraMap R' (D ⧸ K) x` at `p` equals the `m`-th power of the image of
`ζ`. -/
theorem algebraMap_residueField_eq_pow_of_sub_mem {A R' D : Type*} [CommRing A] [CommRing R']
    [CommRing D] [Algebra A R'] [Algebra A D] [Algebra R' D] [IsScalarTower A R' D]
    {J : Ideal R'} {K : Ideal D} (hJK : J ≤ K.comap (algebraMap R' D))
    {ζ : A} {x : R'} {m : ℕ} {p : PrimeSpectrum (D ⧸ K)}
    (hmem : Ideal.Quotient.mk J x - algebraMap A (R' ⧸ J) ζ ^ m ∈
      (p.comap (J.quotientMap K (algebraMap R' D) hJK)).asIdeal) :
    algebraMap (D ⧸ K) p.asIdeal.ResidueField (algebraMap R' (D ⧸ K) x) =
      algebraMap (D ⧸ K) p.asIdeal.ResidueField (algebraMap A (D ⧸ K) ζ) ^ m := by
  have h0 := p.asIdeal.algebraMap_residueField_eq_zero.mpr hmem
  rw [map_sub, map_pow, map_sub, map_pow, sub_eq_zero] at h0
  rw [Ideal.quotientMap_mk, IsScalarTower.algebraMap_apply A R' (R' ⧸ J),
    Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply A R' D]
    at h0
  simpa only [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply] using h0

end PrimeSpectrum
