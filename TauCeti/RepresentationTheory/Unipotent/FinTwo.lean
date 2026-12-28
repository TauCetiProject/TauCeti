/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Unipotent.PowerOrder
public import TauCeti.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.Unipotent.Quotient
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Unipotent.Semisimple
import TauCeti.RepresentationTheory.Unipotent.Solvable

/-!
# Unipotent actions on a plane

In a suitable basis a two-dimensional unipotent representation is given by a single additive
character with values in the ground field. This combines
`Representation.exists_basis_isUpperUnitriangular_of_isUnipotent` with the upper right
coordinate `TauCeti.UpperUnitriangularGroup.finTwoCoord`.

In characteristic `p` this describes every two-dimensional representation of a `p`-group.
A faithful such action forces the group to be elementary abelian. For any nontrivial action
the invariant vectors form the unique stable line, which is therefore preserved by the
normalizer. In particular the vectors fixed by an automorphism of order `p` of a plane form a
line. Conversely, if a group acts faithfully and preserves a line, its Sylow
`p`-subgroup is the common kernel of the actions on the line and the quotient, hence normal.
No finiteness assumption on the group is needed.

See J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
§2.3 (1972), p. 280.
-/

public section

open Module Matrix

namespace Representation

variable {k G V : Type*} [Field k]

section Monoid
variable [Monoid G] [AddCommGroup V] [Module k V]

/-- A unipotent representation on a plane is simultaneously conjugate to upper transvections
whose parameters form a homomorphism to the additive group of the field. -/
theorem exists_basis_upperRightHom_of_isUnipotent (ρ : Representation k G V)
    (hd : finrank k V = 2) (hu : ∀ g, IsNilpotent (ρ g - 1)) :
    ∃ (b : Basis (Fin 2) k V) (χ : G →* Multiplicative k), ∀ g,
      LinearMap.toMatrixAlgEquiv b (ρ g) =
        (GeneralLinearGroup.upperRightHom (χ g).toAdd : Matrix (Fin 2) (Fin 2) k) := by
  have := finite_of_finrank_eq_succ hd
  obtain ⟨n, b, hb⟩ := ρ.exists_basis_isUpperUnitriangular_of_isUnipotent hu
  rw [finrank_eq_card_basis b, Fintype.card_fin] at hd
  subst n
  have hunit (g : G) : IsUnit (ρ g) := by
    simpa using (hu g).isUnit_add_one
  let f := (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp (IsUnit.liftRight ρ hunit)
  let u := f.codRestrict (TauCeti.upperUnitriangularGroup (Fin 2) k) fun g ↦
    TauCeti.UpperUnitriangularGroup.mem_iff.mpr (hb g)
  refine ⟨b, TauCeti.UpperUnitriangularGroup.finTwoCoord.comp u, fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply, TauCeti.UpperUnitriangularGroup.upperRightHom_toAdd_finTwoCoord]
  simp [u, f, IsUnit.coe_liftRight]

/-- A monoid acting faithfully and unipotently on a plane embeds in the additive group of the
ground field. -/
theorem exists_injective_multiplicative_of_isUnipotent (ρ : Representation k G V)
    (hd : finrank k V = 2) (hinj : Function.Injective ρ) (hu : ∀ g, IsNilpotent (ρ g - 1)) :
    ∃ χ : G →* Multiplicative k, Function.Injective χ := by
  obtain ⟨b, χ, hχ⟩ := ρ.exists_basis_upperRightHom_of_isUnipotent hd hu
  refine ⟨χ, fun g h e ↦ hinj ((LinearMap.toMatrixAlgEquiv b).injective ?_)⟩
  rw [hχ, hχ, e]

end Monoid

variable [Group G] [AddCommGroup V] [Module k V] {p : ℕ}

/-- A `p`-group acting faithfully on a plane in characteristic `p` is elementary abelian. -/
theorem isMulCommutative_and_pow_eq_one_of_isPGroup [Fact p.Prime] [CharP k p]
    (ρ : Representation k G V) (hd : finrank k V = 2) (hinj : Function.Injective ρ)
    (hG : IsPGroup p G) : IsMulCommutative G ∧ ∀ g : G, g ^ p = 1 := by
  obtain ⟨χ, hχ⟩ := ρ.exists_injective_multiplicative_of_isUnipotent hd hinj
    (ρ.forall_isNilpotent_sub_one_of_forall_pow_expChar_pow_eq_one
      (hG.exists_pow_pow_eq_one_map ρ))
  refine ⟨IsMulCommutative.of_comm fun g h ↦ hχ (by rw [map_mul, map_mul, mul_comm]), ?_⟩
  intro g
  apply hχ
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

section FixedLine
variable [ExpChar k p]

/-- For a nontrivial representation of a `p`-group on a plane in exponential characteristic
`p`, the invariant vectors form a line. -/
theorem finrank_invariants_eq_one_of_isPGroup (ρ : Representation k G V)
    (hd : finrank k V = 2) (hG : IsPGroup p G) (hne : ρ ≠ trivial k G V) :
    finrank k ρ.invariants = 1 := by
  have := finite_of_finrank_eq_succ hd
  have := nontrivial_of_finrank_pos (by omega : 0 < finrank k V)
  have := Submodule.nontrivial_iff_ne_bot.mpr (ρ.invariants_ne_bot_of_isPGroup hG)
  have hpos := finrank_pos (R := k) (M := ρ.invariants)
  have hlt : ρ.invariants ≠ ⊤ := by
    intro he
    apply hne
    rw [← invariantsSubrepresentation_eq_top_iff]
    apply Subrepresentation.toSubmodule_injective
    simpa only [toSubmodule_invariantsSubrepresentation, Subrepresentation.toSubmodule_top]
      using he
  have := Submodule.finrank_lt hlt
  omega

/-- In characteristic `p`, an automorphism of order `p` of a plane fixes a line pointwise: its
fixed submodule has dimension one. -/
theorem _root_.LinearMap.GeneralLinearGroup.finrank_fixedSubmodule_eq_one_of_orderOf_eq
    [Fact p.Prime] (g : LinearMap.GeneralLinearGroup k V) (hd : finrank k V = 2)
    (hg : orderOf g = p) : finrank k (g : V →ₗ[k] V).fixedSubmodule = 1 := by
  -- The cyclic group generated by `g`, acting on `V`, is a nontrivial `p`-group, whose
  -- invariants are the vectors fixed by `g`.
  let f := LinearMap.GeneralLinearGroup.generalLinearEquiv k V g
  have hf : orderOf f = p := by rw [MulEquiv.orderOf_eq, hg]
  have hP : IsPGroup p (Subgroup.zpowers f) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hf, pow_one])
  have hne : ofDistribMulAction k (Subgroup.zpowers f) V ≠ trivial k (Subgroup.zpowers f) V := by
    intro h
    have hf1 : f = 1 := by
      ext v
      simpa using LinearMap.congr_fun
        (congrArg (· ⟨f, Subgroup.mem_zpowers f⟩) h) v
    rw [hf1, orderOf_one] at hf
    exact (Fact.out : p.Prime).one_lt.ne hf
  have h := finrank_invariants_eq_one_of_isPGroup _ hd hP hne
  rwa [LinearEquiv.invariants_ofDistribMulAction_zpowers,
    LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap] at h

/-- Every stable line of a nontrivial two-dimensional `p`-group action in exponential
characteristic `p` is the line of fixed vectors. -/
theorem eq_invariants_of_finrank_eq_one_of_isPGroup (ρ : Representation k G V)
    (hd : finrank k V = 2) (hG : IsPGroup p G) (hne : ρ ≠ trivial k G V)
    {L : Submodule k V} (hL : finrank k L = 1) (hs : ∀ g, L ≤ L.comap (ρ g)) :
    L = ρ.invariants := by
  have := finite_of_finrank_eq_succ hd
  let W : Subrepresentation ρ := ⟨L, fun g _ hx ↦ hs g hx⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · exact W.toSubmodule_le_invariants_of_isPGroup hG
      (W.toRepresentation.isIrreducible_of_finrank_eq_one hL)
  · rw [hL, ρ.finrank_invariants_eq_one_of_isPGroup hd hG hne]

/-- If a `p`-subgroup acts nontrivially on a plane in exponential characteristic `p`, its
normalizer preserves exactly one line. In particular, for a normal subgroup the whole group
preserves this line. -/
theorem existsUnique_stable_line_normalizer_of_isPGroup (ρ : Representation k G V)
    (hd : finrank k V = 2) {P : Subgroup G} (hP : IsPGroup p P)
    (hne : ρ.comp P.subtype ≠ trivial k P V) :
    ∃! L : Submodule k V, finrank k L = 1 ∧
      ∀ g ∈ Subgroup.normalizer (P : Set G), L ≤ L.comap (ρ g) := by
  let σ : Representation k P V := ρ.comp P.subtype
  refine ⟨σ.invariants,
    ⟨σ.finrank_invariants_eq_one_of_isPGroup hd hP hne,
      fun _ hg _ hx ↦ apply_mem_invariants_of_mem_normalizer hg hx⟩, ?_⟩
  rintro L ⟨hL, hs⟩
  exact σ.eq_invariants_of_finrank_eq_one_of_isPGroup hd hP hne hL
    fun g ↦ hs g (Subgroup.le_normalizer g.property)

end FixedLine

/-- In a faithful action on a plane preserving a line, every Sylow `p`-subgroup is the
common kernel of the actions on the line and the quotient in characteristic `p`. -/
theorem sylow_eq_ker_inf_ker_of_stable_line [Fact p.Prime] [CharP k p]
    (ρ : Representation k G V) (hd : finrank k V = 2) (hinj : Function.Injective ρ)
    {L : Submodule k V} (hL : finrank k L = 1) (hs : ∀ g, L ≤ L.comap (ρ g))
    (P : Sylow p G) :
    (P : Subgroup G) = (ρ.subrepresentation L hs).ker ⊓ (ρ.quotient L hs).ker := by
  have := finite_of_finrank_eq_succ hd
  have hq : finrank k (V ⧸ L) = 1 := by
    have := L.finrank_quotient_add_finrank
    omega
  have hle := le_inf
    ((ρ.subrepresentation L hs).le_ker_of_finrank_eq_one_of_isPGroup hL P.isPGroup)
    ((ρ.quotient L hs).le_ker_of_finrank_eq_one_of_isPGroup hq P.isPGroup)
  refine le_antisymm hle (P.maximal_isPGroup.2 ?_ hle)
  intro g
  obtain ⟨hg, hqg⟩ := Subgroup.mem_inf.mp g.property
  rw [MonoidHom.mem_ker, subrepresentation_apply] at hg
  rw [MonoidHom.mem_ker] at hqg
  have hu : IsNilpotent (ρ g - 1) := by
    apply ρ.isNilpotent_sub_one_of_quotient L hs
    · intro y hy
      simpa only [LinearMap.coe_restrict_apply, one_apply_eq_self] using
        congrArg Subtype.val (DFunLike.congr_fun hg (⟨y, hy⟩ : L))
    · rw [hqg, sub_self]
      exact IsNilpotent.zero
  obtain ⟨n, hn⟩ := Module.End.exists_pow_char_pow_eq_one_of_isNilpotent_sub_one (p := p) hu
  refine ⟨n, Subtype.ext (hinj ?_)⟩
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one] using hn

/-- A faithful action on a plane in characteristic `p` preserves a line if and only if a
given nontrivial Sylow `p`-subgroup is normal. -/
theorem sylow_normal_iff_exists_stable_line [Fact p.Prime] [CharP k p]
    (ρ : Representation k G V) (hd : finrank k V = 2) (hinj : Function.Injective ρ)
    (P : Sylow p G) (hP : (P : Subgroup G) ≠ ⊥) :
    (P : Subgroup G).Normal ↔
      ∃ L : Submodule k V, finrank k L = 1 ∧ ∀ g, L ≤ L.comap (ρ g) := by
  constructor
  · intro hN
    have hne : ρ.comp (P : Subgroup G).subtype ≠ trivial k P V := by
      rw [ne_eq, ρ.comp_subtype_eq_trivial_iff, ρ.ker_eq_bot hinj, le_bot_iff]
      exact hP
    obtain ⟨L, ⟨hL, hs⟩, -⟩ :=
      ρ.existsUnique_stable_line_normalizer_of_isPGroup hd P.isPGroup hne
    rw [Subgroup.normalizer_eq_top] at hs
    exact ⟨L, hL, fun g ↦ hs g (Subgroup.mem_top g)⟩
  · rintro ⟨L, hL, hs⟩
    rw [ρ.sylow_eq_ker_inf_ker_of_stable_line hd hinj hL hs P]
    infer_instance

end Representation
