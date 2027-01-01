/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Coinduced
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
import TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet
import TauCeti.RepresentationTheory.Smooth.Jacquet
import TauCeti.RepresentationTheory.Smooth.Jacquet.FinitelyGenerated

/-!
# Iwahori invariants and the unramified principal series

Let `F` be a nonarchimedean local field of residue characteristic `p`, let `Iw` be the Iwahori
subgroup of `GL_n(F)`, and let `k` be an algebraically closed field in which `p` is invertible. This
file proves the theorem of Borel and Casselman that the irreducible smooth representations of
`GL_n(F)` over `k` with a nonzero `Iw`-fixed vector are those that embed into an unramified
principal series. As a consequence every character of the spherical Hecke algebra of `GL_n(F)` that
occurs in a smooth representation, irreducible or not, is the spherical character of an unramified
principal series.

The unramified principal series attached to `a : Fin n → kˣ` is the coinduction to `GL_n(F)` of the
character `∏ j, a j ^ v_F(b j j)` of an upper triangular matrix `b`
(`TauCeti.unramifiedTorusCharacter`). The coinduction is not normalised by a square root of the
modulus character of the group of upper triangular matrices. Such a square root, which depends on
the choice of a square root in `k` of the order of the residue field, is itself an unramified
character, so the normalisation only changes the parameter `a`. The functions in the coinduction are
arbitrary, but the image of a smooth representation under an intertwining map consists of smooth
vectors. So nothing changes if the coinduction is replaced by its subspace of smooth vectors, which
is the usual principal series.

The assumption that `p` is invertible in `k` is made in the form that the pro-`p` Iwahori subgroup
`I₁` has invertible pro-order (`TauCeti.HasUnitProOrder`). The pro-order of `Iw` itself need not be
invertible.

## The argument

Frobenius reciprocity (`Representation.jacquetRepCoindEquiv`) identifies the intertwining maps from
`V` to the principal series of a character `χ` of the diagonal torus `T` with the equivariant linear
forms on the Jacquet module `V_N` with values in the line of `χ`. If `V` is finitely generated, then
`V_N` is a finitely generated representation of `T`, and `T` is commutative, so a nonzero vector `s`
of `V_N` gives a nonzero form of this kind, for some `χ` that is trivial on the stabilizer of `s`.
The projection `V → V_N` is injective on the `Iw`-fixed vectors, and for the image `s` of an
`Iw`-fixed vector this stabilizer contains the group `T(𝒪)` of integral points, so that `χ` is
unramified. Conversely, an equivariant linear form for an unramified character `χ` gives a nonzero
vector of `V_N` fixed by the compact group `T(𝒪)`, which lifts to an `Iw`-fixed vector of `V`.

## Main results

* `Representation.exists_intertwiningMap_coind_ne_zero_of_coinvariantsMk_ne_zero`: a finitely
  generated smooth representation with nonzero Jacquet module has a nonzero intertwining map to the
  principal series of a smooth character.
* `Representation.invariants_iwahori_ne_bot_iff_exists_intertwiningMap_coind_ne_zero`: a finitely
  generated smooth representation has a nonzero `Iw`-fixed vector exactly when it has a nonzero
  intertwining map to an unramified principal series.
* `Representation.IsIrreducible.invariants_iwahori_ne_bot_iff_exists_injective_coind`:
  for an irreducible representation, this map is an embedding.
* `Representation.HasSphericalCharacter.exists_coind_unramifiedTorusCharacter`: a spherical
  character of a smooth representation is that of an unramified principal series.
* `Representation.exists_hasSphericalCharacter_coind_unramifiedTorusCharacter`: if the pro-order of
  `GL_n(𝒪[F])` is invertible in `k`, then every character of the spherical Hecke algebra is the
  spherical character of an unramified principal series.

## References

* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, §4.
* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, Propositions 2.4–2.6.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3.
-/

public section

open HeckeRing.GLn Matrix TauCeti ValuativeRel
open scoped MonoidAlgebra

namespace Representation

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Maps to the principal series from the Jacquet module.** Let `ρ` be a finitely generated smooth
representation of `GL_m(F)` over an algebraically closed field, and `v` a vector with nonzero class
in the Jacquet module. Then there are a character `χ` of the diagonal torus with open kernel, which
is trivial on every diagonal matrix fixing `v`, and a nonzero intertwining map from `ρ` to the
principal series of `χ`. -/
theorem exists_intertwiningMap_coind_ne_zero_of_coinvariantsMk_ne_zero {k V m : Type*} [Field k]
    [IsAlgClosed k] [AddCommGroup V] [Module k V] [Fintype m] [LinearOrder m]
    (ρ : Representation k (GL m F) V) [IsSmooth ρ] [Module.Finite k[GL m F] ρ.asModule] {v : V}
    (hv : Coinvariants.mk (ρ.comp (upperUnitriangularGroup m F).subtype) v ≠ 0) :
    ∃ χ : (m → Fˣ) →* kˣ, IsOpen (χ.ker : Set (m → Fˣ)) ∧
      (∀ t, ρ (GeneralLinearGroup.diagonal t) v = v → χ t = 1) ∧
      ∃ Φ : IntertwiningMap ρ (coind (upperTriangularGroup m F).subtype
        ((ofLinearCharacter χ).comp UpperTriangularGroup.diag)), Φ ≠ 0 := by
  have : CompactSpace (GL m F ⧸ upperTriangularGroup m F) :=
    blockTriangularGroup_eq_upperTriangularGroup_of_strictMono (R := F) (m := m) strictMono_id ▸
      compactSpace_quotient_blockTriangularGroup id
  have := ρ.finite_asModule_jacquetRep
  have hS := IsSmooth.isOpen_stabilizer (ρ := ρ.jacquetRep)
    (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m F).subtype) v)
  have := (IsCompactlyGeneratedGroup.pi
    fun _ : m ↦ isCompactlyGeneratedGroup_units F).fg_quotient hS
  obtain ⟨χ, hχ, ℓ, hℓ⟩ := ρ.jacquetRep.exists_linearCharacter_intertwiningMap_ne_zero hv
  exact ⟨χ, Subgroup.isOpen_mono (fun t ht ↦ hχ t ht) hS,
    fun t ht ↦ hχ t (by rw [jacquetRep_apply_mk, ht]),
    ρ.jacquetRepCoindEquiv _ ℓ, (LinearEquiv.map_ne_zero_iff _).2 hℓ⟩

section Iwahori

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
  (ρ : Representation k (GL (Fin n) F) V) [IsSmooth ρ]

/-- **Iwahori-fixed vectors give maps to the unramified principal series.** A finitely generated
smooth representation of `GL_n(F)` over an algebraically closed field with a nonzero vector fixed by
the Iwahori subgroup has a nonzero intertwining map to an unramified principal series. -/
theorem exists_intertwiningMap_coind_ne_zero_of_mem_invariants_iwahori [IsAlgClosed k]
    [Module.Finite k[GL (Fin n) F] ρ.asModule]
    (hI : HasUnitProOrder k
      ((iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) {v : V}
    (hv : v ∈ invariants (ρ.comp
      ((iwahori (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subtype))
    (hv0 : v ≠ 0) :
    ∃ (a : Fin n → kˣ) (Φ : IntertwiningMap ρ (coind (upperTriangularGroup (Fin n) F).subtype
      ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag))),
      Φ ≠ 0 := by
  obtain ⟨χ, -, hχ, hΦ⟩ := ρ.exists_intertwiningMap_coind_ne_zero_of_coinvariantsMk_ne_zero
    fun h ↦ hv0 <| (ρ.bijOn_coinvariantsMk_invariants_iwahori_integer hI).injOn hv (zero_mem _)
      (h.trans (map_zero _).symm)
  obtain ⟨a, rfl⟩ := exists_eq_unramifiedTorusCharacter_iff.2 fun t ht ↦
    hχ t (hv ⟨_, (valuation F).diagGL_mem_map_iwahori_integer_iff.2 ht⟩)
  exact ⟨a, hΦ⟩

/-- **Maps to the unramified principal series give Iwahori-fixed vectors.** A smooth representation
of `GL_n(F)` with a nonzero intertwining map to an unramified principal series has a nonzero vector
fixed by the Iwahori subgroup. The field of coefficients need not be algebraically closed, and the
representation need not be finitely generated. -/
theorem invariants_iwahori_ne_bot_of_intertwiningMap_coind
    (hI : HasUnitProOrder k
      ((iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))))
    {a : Fin n → kˣ} {Φ : IntertwiningMap ρ (coind (upperTriangularGroup (Fin n) F).subtype
      ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag))}
    (hΦ : Φ ≠ 0) :
    invariants (ρ.comp ((iwahori (Fin n) 𝒪[F]).map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subtype) ≠ ⊥ := by
  obtain ⟨y, hy⟩ : ∃ y, (ρ.jacquetRepCoindEquiv _).symm Φ y ≠ 0 := by
    by_contra! h
    exact hΦ ((LinearEquiv.map_eq_zero_iff _).1 (IntertwiningMap.ext (LinearMap.ext h)))
  -- The group `C` of integral points of the torus is compact, so the orbit of `y` under it is
  -- finite, and the unramified character is trivial on it.
  set C := ((iwahori (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).comap
    (GeneralLinearGroup.diagonal (R := F) (n := Fin n))
  let σ : Representation k C _ := ρ.jacquetRep.comp C.subtype
  let ℓ : IntertwiningMap σ (ofLinearCharacter ((unramifiedTorusCharacter F a).comp C.subtype)) :=
    ((ρ.jacquetRepCoindEquiv _).symm Φ).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
      fun t v ↦ by simpa [σ] using ((ρ.jacquetRepCoindEquiv _).symm Φ).isIntertwining _ _ (t : _) v
  have hfin : σ.IsGFinite y := (σ.isGFinite_iff y).2 <|
    FiniteDimensional.span_of_finite k (σ.isLocallyConstant_orbit y).range_finite
  obtain ⟨w, hw0, hw⟩ := ℓ.exists_ne_zero_forall_apply_eq_smul hfin hy
  have hwC : w ∈ invariants σ := fun t ↦ by
    have ht := unramifiedTorusCharacter_apply_of_valuation_eq_one a
      ((valuation F).diagGL_mem_map_iwahori_integer_iff.1 t.property)
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, ht, Units.val_one, one_smul]
      using hw t
  obtain ⟨x, hx, hxw⟩ := (ρ.bijOn_coinvariantsMk_invariants_iwahori_integer hI).surjOn hwC
  exact (Submodule.ne_bot_iff _).2 ⟨x, hx, fun h ↦ hw0 (by rw [← hxw, h, map_zero])⟩

/-- **The theorem of Borel and Casselman for finitely generated representations.** A finitely
generated smooth representation of `GL_n(F)` over an algebraically closed field has a nonzero vector
fixed by the Iwahori subgroup exactly when it has a nonzero intertwining map to an unramified
principal series. -/
theorem invariants_iwahori_ne_bot_iff_exists_intertwiningMap_coind_ne_zero [IsAlgClosed k]
    [Module.Finite k[GL (Fin n) F] ρ.asModule]
    (hI : HasUnitProOrder k
      ((iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) :
    invariants (ρ.comp ((iwahori (Fin n) 𝒪[F]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subtype) ≠ ⊥ ↔
      ∃ (a : Fin n → kˣ) (Φ : IntertwiningMap ρ (coind (upperTriangularGroup (Fin n) F).subtype
        ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag))),
        Φ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨a, Φ, hΦ⟩ ↦ ρ.invariants_iwahori_ne_bot_of_intertwiningMap_coind hI hΦ⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  exact ρ.exists_intertwiningMap_coind_ne_zero_of_mem_invariants_iwahori hI hv hv0

/-- **The theorem of Borel and Casselman.** An irreducible smooth representation of `GL_n(F)` over
an algebraically closed field has a nonzero vector fixed by the Iwahori subgroup exactly when it
embeds into an unramified principal series. -/
theorem IsIrreducible.invariants_iwahori_ne_bot_iff_exists_injective_coind
    [IsAlgClosed k] [hρ : ρ.IsIrreducible]
    (hI : HasUnitProOrder k
      ((iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) :
    invariants (ρ.comp ((iwahori (Fin n) 𝒪[F]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subtype) ≠ ⊥ ↔
      ∃ (a : Fin n → kˣ) (Φ : IntertwiningMap ρ (coind (upperTriangularGroup (Fin n) F).subtype
        ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag))),
        Function.Injective Φ := by
  have := hρ.nontrivial
  rw [ρ.invariants_iwahori_ne_bot_iff_exists_intertwiningMap_coind_ne_zero hI]
  refine exists_congr fun a ↦ exists_congr fun Φ ↦
    ⟨(IsIrreducible.injective_or_eq_zero Φ).resolve_right, ?_⟩
  rintro h rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (h (by simp))

end Iwahori

section Spherical

variable {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}

/-- **Spherical characters come from the unramified principal series.** Let `ρ` be a smooth
representation of `GL_n(F)` over an algebraically closed field. If the spherical Hecke algebra acts
on the nonzero space of `GL_n(𝒪[F])`-fixed vectors of `ρ` through a character `θ`, then `θ` is the
spherical character of an unramified principal series. -/
theorem HasSphericalCharacter.exists_coind_unramifiedTorusCharacter {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : Representation k (GL (Fin n) F) V} [IsSmooth ρ]
    (hI : HasUnitProOrder k
      ((iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))))
    {θ : (integralGL 𝒪[F] F (Fin n)).HeckeFunctionAlgebra k →ₐ[k] k}
    (h : ρ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin n)) θ) :
    ∃ a : Fin n → kˣ, (coind (upperTriangularGroup (Fin n) F).subtype
      ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp
        UpperTriangularGroup.diag)).HasSphericalCharacter (integralGL 𝒪[F] F (Fin n)) θ := by
  have hnt := h.nontrivial
  obtain ⟨⟨v, hv⟩, hv0⟩ :=
    exists_ne (0 : weightSpace (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype) 1)
  have hvK := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv
  -- The subrepresentation generated by a spherical vector `v` has the same spherical character.
  let σ := (ρ.cyclicSubrepresentation v).toRepresentation
  let w : (ρ.cyclicSubrepresentation v).toSubmodule := ⟨v, mem_cyclicSubrepresentation_self v⟩
  have hw0 : w ≠ 0 := fun h ↦ hv0 (Subtype.ext congr(($h).val))
  have hw : w ∈ weightSpace (σ.comp (integralGL 𝒪[F] F (Fin n)).subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦ Subtype.ext (hvK g hg)
  have hσ : σ.HasSphericalCharacter (integralGL 𝒪[F] F (Fin n)) θ :=
    h.of_injective (nontrivial_of_ne ⟨w, hw⟩ 0 fun h ↦ hw0 congr(($h).val))
      _ (ρ.cyclicSubrepresentation v).subtype_injective
  obtain ⟨a, Φ, hΦ⟩ := σ.exists_intertwiningMap_coind_ne_zero_of_mem_invariants_iwahori hI (v := w)
    (fun u ↦ Subtype.ext (hvK u (Subgroup.map_le_range _ _ u.property))) hw0
  have hBK (g : GL (Fin n) F) : ∃ b ∈ upperTriangularGroup (Fin n) F,
      ∃ c ∈ integralGL 𝒪[F] F (Fin n), g = b * c := by
    rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
    exact exists_mem_blockTriangularGroup_mul_mem_integralGL 𝒪[F] id g
  have hcoind := hasSphericalCharacter_coind
    ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp UpperTriangularGroup.diag) hBK
    fun b hb ↦ by
      have hb' (i : Fin n) : valuation F (UpperTriangularGroup.diag b i : F) = 1 := by
        obtain ⟨u, hu⟩ := diag_mem_range_unitsMap_of_mem_integralGL (R := 𝒪[F]) hb i
        exact (normalizedValuation_eq_one_iff _).1 (hu ▸ normalizedValuation_integerUnits u)
      rw [MonoidHom.comp_apply, ofLinearCharacter_eq_smul_one,
        unramifiedTorusCharacter_apply_of_valuation_eq_one a hb', Units.val_one, one_smul]
  -- The image of `v` is nonzero, as `v` generates the source of `Φ`.
  have hΦw : Φ w ≠ 0 := fun h0 ↦ hΦ <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    have h (g) : ρ g v ∈ (LinearMap.ker Φ.toLinearMap).map (Submodule.subtype _) :=
      ⟨σ g w, by simpa [h0] using Φ.isIntertwining _ _ g w, rfl⟩
    obtain ⟨y, hy, hyx⟩ := mem_of_mem_cyclicSubrepresentation h x.property
    obtain rfl := Subtype.ext hyx
    exact hy
  exact ⟨a, hσ.eq_of_apply_ne_zero hcoind Φ hw hΦw ▸ hcoind⟩

/-- **Every character of the spherical Hecke algebra comes from an unramified principal series.**
Let `k` be an algebraically closed field in which the pro-order of `GL_n(𝒪[F])` is invertible, for
instance of characteristic zero. Every character of the spherical Hecke algebra of `GL_n(F)` over
`k` is the spherical character of the unramified principal series of some `a : Fin n → kˣ`. -/
theorem exists_hasSphericalCharacter_coind_unramifiedTorusCharacter
    (hK : HasUnitProOrder k (integralGL 𝒪[F] F (Fin n)))
    (θ : (integralGL 𝒪[F] F (Fin n)).HeckeFunctionAlgebra k →ₐ[k] k) :
    ∃ a : Fin n → kˣ, (coind (upperTriangularGroup (Fin n) F).subtype
      ((ofLinearCharacter (unramifiedTorusCharacter F a)).comp
        UpperTriangularGroup.diag)).HasSphericalCharacter (integralGL 𝒪[F] F (Fin n)) θ := by
  obtain ⟨W, _, _, σ, hσ, -, h⟩ := exists_isIrreducible_hasSphericalCharacter
    (isOpen_integralGL_integer F (Fin n)) hK θ
  exact h.exists_coind_unramifiedTorusCharacter hK.map_iwahori_integer.map_iwahoriOne_integer

end Spherical

end Representation
