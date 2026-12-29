/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# The dimension of the general fibre

Let `f : Y → X` be a morphism of affine schemes of finite type over a field `k`, with `X` integral
and `Y` irreducible. Over a nonempty open subset of `X`, every nonempty fibre over a closed point
has dimension exactly `dim Y - dim X`
(`TauCeti.exists_ne_zero_forall_ringKrullDim_eq_add_ringKrullDim_quotient_map`).

By generic freeness there is a nonzero `a ∈ O(X)` such that the stalks of `O(Y)` over the points of
`D(a)` are free, so `Y → X` is flat over `D(a)`. At a closed point `P` of the fibre over a closed
point `m ∈ D(a)`, the dimension formula for flat local homomorphisms reads
`ht P = ht m + ht (P / m O(Y))`. In a scheme of finite type over a field that is irreducible, the
height of a closed point is the dimension, so `ht P = dim Y` and `ht m = dim X`; and `P` can be
chosen of maximal height in the fibre, so that the last term is the dimension of the fibre.

Over an algebraically closed field a general fibre is the fibre through a general rational point of
`Y`. This gives the dimension of the closure of the image of a morphism `Y → X` from an integral
scheme, as the dimension of `Y` minus that of the fibre of `Y → X` through some rational point
(`TauCeti.exists_algHom_ringKrullDim_eq_add_ringKrullDim_quotient_map_ker`).

## Main results

* `TauCeti.exists_ne_zero_forall_ringKrullDim_eq_add_ringKrullDim_quotient_map`: for a finite-type
  domain `A` and a finite-type `A`-algebra `B` with irreducible spectrum, there is `a ≠ 0` in `A`
  with `dim B = dim A + dim (B ⧸ m B)` for every maximal ideal `m` not containing `a` with
  `m B ≠ B`.
* `TauCeti.exists_algHom_ringKrullDim_eq_add_ringKrullDim_quotient_map_ker`: for `f : S → B` with
  `B` a domain over an algebraically closed field, `dim B` is `dim (S ⧸ ker f)` plus the dimension
  of the fibre through some rational point of `Spec B`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  Exercise II.3.22.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1986), Theorem 15.1 and
  Theorem 24.1.
-/

public section

namespace TauCeti

variable (k : Type*) {A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B]

/-- If the localization of `B` at the prime `m` of `A` is a free `A_m`-module, then the local rings
of `B` at the primes over `m` are flat over `A`. -/
private theorem flat_localization_atPrime_of_mem_freeLocus (m : Ideal A) [m.IsPrime]
    (hm : ⟨m, inferInstance⟩ ∈ Module.freeLocus A B) (P : Ideal B) [P.IsPrime] [P.LiesOver m] :
    Module.Flat A (Localization.AtPrime P) := by
  have := Module.mem_freeLocus.mp hm
  have : Module.Flat A (LocalizedModule m.primeCompl B) :=
    .trans A (Localization.AtPrime m) _
  let Bm := Localization (Algebra.algebraMapSubmonoid B m.primeCompl)
  have : Module.Flat A Bm := .of_linearEquiv
    (IsLocalizedModule.iso m.primeCompl (IsScalarTower.toAlgHom A B Bm).toLinearMap).symm
  have hle : Algebra.algebraMapSubmonoid B m.primeCompl ≤ P.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩ hxP
    exact hx (by rwa [P.over_def m])
  let : Algebra Bm (Localization.AtPrime P) := IsLocalization.localizationAlgebraOfSubmonoidLe
    Bm (Localization.AtPrime P) _ _ hle
  have : IsScalarTower B Bm (Localization.AtPrime P) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have : IsScalarTower A Bm (Localization.AtPrime P) := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A B Bm, ← IsScalarTower.algebraMap_apply B Bm,
      ← IsScalarTower.algebraMap_apply A B]
  have : IsLocalization (P.primeCompl.map (algebraMap B Bm)) (Localization.AtPrime P) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ _ hle
  have : Module.Flat Bm (Localization.AtPrime P) :=
    IsLocalization.flat _ (P.primeCompl.map (algebraMap B Bm))
  exact .trans A Bm _

/-- **The dimension of the general fibre.** Let `A` be a domain and `B` an `A`-algebra with
irreducible spectrum, both of finite type over a field `k`. There is a nonzero `a ∈ A` such that
every nonempty fibre of `Spec B → Spec A` over a closed point of `D(a)` has dimension
`dim B - dim A`. -/
theorem exists_ne_zero_forall_ringKrullDim_eq_add_ringKrullDim_quotient_map [IsDomain A]
    [IrreducibleSpace (PrimeSpectrum B)] [IsScalarTower k A B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] :
    ∃ a : A, a ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → a ∉ m → m.map (algebraMap A B) ≠ ⊤ →
      ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ m.map (algebraMap A B)) := by
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType k A B
  have := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨_, ⟨a, rfl⟩, ha, hfree⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).mem_nhds_iff.mp
      (Module.freeLocus_mem_nhds_bot (B := B) B)
  refine ⟨a, by simpa using ha, fun m hm ham hmB ↦ ?_⟩
  -- A maximal ideal `P` of `B` over `m` whose height modulo `m B` is the dimension of the fibre.
  have : Nontrivial (B ⧸ m.map (algebraMap A B)) := Ideal.Quotient.nontrivial_iff.mpr hmB
  have := finiteRingKrullDim_of_finiteType k (B ⧸ m.map (algebraMap A B))
  obtain ⟨Q, hQ, hQh⟩ := Ideal.exists_isMaximal_height (R := B ⧸ m.map (algebraMap A B))
  set P := Q.comap (Ideal.Quotient.mk (m.map (algebraMap A B)))
  have : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have : Q.LiesOver P := ⟨rfl⟩
  have hmP : m.map (algebraMap A B) ≤ P := fun x hx ↦ by
    simp [P, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have : P.LiesOver m := ⟨hm.eq_of_le (Ideal.IsPrime.under A P).ne_top
    (Ideal.map_le_iff_le_comap.mp hmP)⟩
  let := Localization.AtPrime.algebraOfLiesOver m P
  have := flat_localization_atPrime_of_mem_freeLocus m (hfree ham) P
  have : Module.Flat (Localization.AtPrime m) (Localization.AtPrime P) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime m) m.primeCompl _).mpr this
  have hmap : (IsLocalRing.maximalIdeal (Localization.AtPrime m)).map
      (algebraMap (Localization.AtPrime m) (Localization.AtPrime P)) =
        (m.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have h := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (Localization.AtPrime m) (S := Localization.AtPrime P)
  rwa [hmap, ← ringKrullDim_eq_of_ringEquiv (Localization.AtPrime.quotientEquiv _ P Q).toRingEquiv,
    IsLocalization.AtPrime.ringKrullDim_eq_height P,
    IsLocalization.AtPrime.ringKrullDim_eq_height m,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q, hQh, height_eq_ringKrullDim_of_isMaximal k,
    height_eq_ringKrullDim_of_isMaximal k] at h

/-- **The dimension of the closure of an image.** Let `f : S → B` be a homomorphism of algebras of
finite type over an algebraically closed field, with `B` a domain. For some rational point `g` of
`Spec B`, the dimension of `B` is that of `S ⧸ ker f`, the coordinate ring of the closure of the
image of `Spec B → Spec S`, plus that of the fibre through `g`. -/
theorem exists_algHom_ringKrullDim_eq_add_ringKrullDim_quotient_map_ker {k S B : Type*} [Field k]
    [IsAlgClosed k] [CommRing S] [CommRing B] [IsDomain B] [Algebra k S] [Algebra k B]
    [Algebra.FiniteType k S] [Algebra.FiniteType k B] (f : S →ₐ[k] B) :
    ∃ g : B →ₐ[k] k, ringKrullDim B = ringKrullDim (S ⧸ RingHom.ker (f : S →+* B)) +
      ringKrullDim (B ⧸ (RingHom.ker (g.comp f : S →+* k)).map (f : S →+* B)) := by
  let A := S ⧸ RingHom.ker (f : S →+* B)
  let i : A →+* B := RingHom.kerLift (f : S →+* B)
  have hi : Function.Injective i := RingHom.kerLift_injective _
  let : Algebra A B := i.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : IsDomain A := hi.isDomain i
  -- A rational point `g` of `Spec B` that maps into the open set of known fibre dimension.
  obtain ⟨a, ha, hfib⟩ := exists_ne_zero_forall_ringKrullDim_eq_add_ringKrullDim_quotient_map k
    (A := A) (B := B)
  obtain ⟨g, hg⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k)
    ((map_ne_zero_iff i hi).mpr ha)
  refine ⟨g, ?_⟩
  let m : Ideal A := RingHom.ker ((g : B →+* k).comp i)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨algebraMap k A c, (g.comp f).commutes c⟩
  have hmg : m.map (algebraMap A B) ≤ RingHom.ker (g : B →+* k) :=
    Ideal.map_le_iff_le_comap.mpr fun _ h ↦ h
  have hmap : m.map (algebraMap A B) =
      (RingHom.ker (g.comp f : S →+* k)).map (f : S →+* B) := by
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m, Ideal.map_map]
    rfl
  rw [hfib m hm hg (ne_top_of_le_ne_top (RingHom.ker_ne_top _) hmg), hmap]

end TauCeti
