/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.RepresentationTheory.Whittaker.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Normalizer
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Whittaker data for the upper-unitriangular group

Let `F` be a topological field and `ψ` a nontrivial continuous unitary character of `F` such that
every continuous unitary character of `F` is `x ↦ ψ (a x)` for some `a`. This holds for every
nontrivial continuous `ψ` over a nonarchimedean local field, and for the standard characters of
`ℝ` and `ℂ`. Then the continuous unitary characters of the upper-unitriangular group `Uₙ₊₁(F)` are
`u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)`, and the generic ones are those with all `aᵢ ≠ 0`. An upper-triangular
matrix `g` acts on the coefficients through the simple roots `gᵢᵢ / gᵢ₊₁,ᵢ₊₁`.

Let `H` be a topological group embedded in `GLₙ₊₁(F)` with image containing `Uₙ₊₁(F)`, such as
`SLₙ₊₁(F)`. The Whittaker data of `H` are then the quotient of `(Fˣ)ⁿ` by the values of the simple
roots on the upper-triangular elements of `H`.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.simpleRootSubgroup`: the simple root subgroups of `GLₙ₊₁`.
* `TauCeti.UpperTriangularGroup.simpleRootHom`: the simple roots on the upper-triangular group.
* `TauCeti.UpperUnitriangularGroup.exists_eq_adjacentContinuousChar`: every continuous unitary
  character of `Uₙ₊₁(F)` has coefficients.
* `TauCeti.SubgroupCharacter.smul_mk_eq_self_iff_mem_center`: the stabilizer of a generic character
  in the diagonal torus is the centre.
* `TauCeti.WhittakerDatum.equivOfIsEmbedding`: the Whittaker data of `H`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

open Matrix Topology

namespace TauCeti

namespace UpperTriangularGroup

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The simple roots `g ↦ gᵢᵢ / gᵢ₊₁,ᵢ₊₁` of `GLₙ₊₁` on the upper-triangular group. -/
def simpleRootHom : upperTriangularGroup (Fin (n + 1)) R →* (Fin n → Rˣ) where
  toFun g i := diag g i.castSucc / diag g i.succ
  map_one' := by ext; simp
  map_mul' g h := by
    funext i
    simp only [map_mul, Pi.mul_apply, mul_div_mul_comm]

variable {R n}

@[simp]
theorem simpleRootHom_apply (g : upperTriangularGroup (Fin (n + 1)) R) (i : Fin n) :
    simpleRootHom R n g i = diag g i.castSucc / diag g i.succ :=
  (rfl)

/-- The simple roots of `GLₙ₊₁` take all tuples of values, already on the diagonal matrices. -/
theorem exists_simpleRootHom_diagonalHom_eq (b : Fin n → Rˣ) :
    ∃ t : Fin (n + 1) → Rˣ, simpleRootHom R n (diagonalHom t) = b := by
  refine ⟨Fin.partialProd b⁻¹, funext fun i ↦ ?_⟩
  simp [Fin.partialProd_succ]

theorem simpleRootHom_surjective : Function.Surjective (simpleRootHom R n) := fun b ↦
  let ⟨t, ht⟩ := exists_simpleRootHom_diagonalHom_eq b
  ⟨diagonalHom t, ht⟩

end UpperTriangularGroup

namespace UpperUnitriangularGroup

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The root subgroup `{1 + c Eᵢ,ᵢ₊₁}` of `GLₙ₊₁(R)` for the `i`-th simple root. -/
def simpleRootSubgroup (i : Fin n) : Subgroup (GL (Fin (n + 1)) R) :=
  (transvectionHom i.castSucc_lt_succ.ne).range

@[simp]
theorem mem_simpleRootSubgroup_iff {i : Fin n} {g : GL (Fin (n + 1)) R} :
    g ∈ simpleRootSubgroup R i ↔ ∃ c, transvectionUnit i.castSucc_lt_succ.ne c = g := by
  simp [simpleRootSubgroup, Multiplicative.exists]

/-- Conjugation by an upper-triangular matrix multiplies the coefficients of a character of
`Uₙ₊₁(R)` by the values of the simple roots. -/
theorem adjacentChar_conj {M : Type*} [Monoid M] (ψ : AddChar R M) (a : Fin n → R)
    (g : upperTriangularGroup (Fin (n + 1)) R) (u : upperUnitriangularGroup (Fin (n + 1)) R)
    (h : (g : GL (Fin (n + 1)) R) * (u : GL (Fin (n + 1)) R) * (g : GL (Fin (n + 1)) R)⁻¹ ∈
      upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentChar ψ a ⟨(g : GL (Fin (n + 1)) R) * (u : GL (Fin (n + 1)) R) *
      (g : GL (Fin (n + 1)) R)⁻¹, h⟩ =
      adjacentChar ψ (fun i ↦ a i * UpperTriangularGroup.simpleRootHom R n g i) u := by
  -- write `g = v t` with `v` unitriangular and `t` diagonal
  set t := UpperTriangularGroup.diag g with ht
  let v : upperUnitriangularGroup (Fin (n + 1)) R :=
    ⟨g * (GeneralLinearGroup.diagonal t)⁻¹,
      (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff g t).2 rfl⟩
  have hv : (⟨(g : GL (Fin (n + 1)) R) * (u : GL (Fin (n + 1)) R) *
      (g : GL (Fin (n + 1)) R)⁻¹, h⟩ : upperUnitriangularGroup _ R) = v * diagGLConj t u * v⁻¹ :=
    Subtype.ext (by simp [v, coe_diagGLConj_apply, mul_assoc])
  have hcomm : adjacentHom R n (v * diagGLConj t u * v⁻¹) = adjacentHom R n (diagGLConj t u) := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have hval : adjacentChar ψ a (v * diagGLConj t u * v⁻¹) = adjacentChar ψ a (diagGLConj t u) := by
    simp only [adjacentChar_apply, ← toAdd_adjacentHom_apply, hcomm]
  rw [hv, hval]
  exact (DFunLike.congr_fun (adjacentChar_comp_diagGLConj t ψ a) u).trans
    (by simp [ht, div_eq_mul_inv])

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R] {ψ : AddChar R Circle}

/-- The continuous unitary character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` of `Uₙ₊₁(R)`. -/
noncomputable def adjacentContinuousChar (hψ : Continuous ψ) (a : Fin n → R) :
    upperUnitriangularGroup (Fin (n + 1)) R →ₜ* Circle where
  toMonoidHom := adjacentChar ψ a
  continuous_toFun := by
    refine (Continuous.congr ?_ fun u ↦ (adjacentChar_apply ψ a u).symm)
    refine hψ.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_)
    exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem _ _

/-- The homomorphism underlying `adjacentContinuousChar hψ a` is `adjacentChar ψ a`. -/
theorem toMonoidHom_adjacentContinuousChar (hψ : Continuous ψ) (a : Fin n → R) :
    (adjacentContinuousChar hψ a).toMonoidHom = adjacentChar ψ a :=
  (rfl)

@[simp]
theorem adjacentContinuousChar_apply (hψ : Continuous ψ) (a : Fin n → R)
    (u : upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentContinuousChar hψ a u = adjacentChar ψ a u :=
  (rfl)

/-- **The continuous characters of `Uₙ₊₁(R)`.** If every continuous unitary character of `R` is a
shift of `ψ`, then every continuous unitary character of `Uₙ₊₁(R)` is
`u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` for some coefficients `a`. -/
theorem exists_eq_adjacentContinuousChar (hψ : Continuous ψ)
    (hsurj : ∀ χ : AddChar R Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (χ : upperUnitriangularGroup (Fin (n + 1)) R →ₜ* Circle) :
    ∃ a, χ = adjacentContinuousChar hψ a := by
  have hcont (i : Fin n) : Continuous (simpleRootChar χ.toMonoidHom i) := by
    refine Continuous.congr (χ.continuous_toFun.comp (continuous_induced_rng.2 ?_)) fun c ↦
      (simpleRootChar_apply χ.toMonoidHom i c).symm
    exact (continuous_transvectionUnit i.castSucc_lt_succ.ne).congr fun c ↦
      (coe_transvection i.castSucc_lt_succ c).symm
  choose a ha using fun i ↦ hsurj _ (hcont i)
  exact ⟨a, ContinuousMonoidHom.toMonoidHom_injective (eq_adjacentChar_iff.2 ha)⟩

end Topology

end UpperUnitriangularGroup

namespace WhittakerDatum

open UpperUnitriangularGroup

variable {F : Type*} [Field F] [TopologicalSpace F] {n : ℕ}
  {H : Type*} [Group H] [TopologicalSpace H]

/-- The values `(gᵢᵢ / gᵢ₊₁,ᵢ₊₁)ᵢ` of the simple roots on the upper-triangular elements `g` of a
subgroup `K` of `GLₙ₊₁(F)`. -/
def simpleRootValues (K : Subgroup (GL (Fin (n + 1)) F)) : Subgroup (Fin n → Fˣ) :=
  (K.subgroupOf (upperTriangularGroup (Fin (n + 1)) F)).map (UpperTriangularGroup.simpleRootHom F n)

omit [TopologicalSpace F] in
theorem mem_simpleRootValues_iff {K : Subgroup (GL (Fin (n + 1)) F)} {b : Fin n → Fˣ} :
    b ∈ simpleRootValues K ↔ ∃ g : upperTriangularGroup (Fin (n + 1)) F,
      (g : GL (Fin (n + 1)) F) ∈ K ∧ UpperTriangularGroup.simpleRootHom F n g = b :=
  Iff.rfl

omit [TopologicalSpace F] in
/-- On the whole of `GLₙ₊₁(F)` the simple roots take all tuples of values. -/
@[simp]
theorem simpleRootValues_top :
    simpleRootValues (⊤ : Subgroup (GL (Fin (n + 1)) F)) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun b ↦
    let ⟨g, hg⟩ := UpperTriangularGroup.simpleRootHom_surjective b
    mem_simpleRootValues_iff.2 ⟨g, Subgroup.mem_top _, hg⟩

variable (φ : H →ₜ* GL (Fin (n + 1)) F)

variable [IsTopologicalGroup H] in
/-- The Whittaker data of `H`, for a homomorphism `φ : H → GLₙ₊₁(F)`, with respect to the preimages
of the upper-unitriangular group and of its simple root subgroups. -/
abbrev OfHom : Type _ :=
  WhittakerDatum ((upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _))
    fun i : Fin n ↦ (simpleRootSubgroup F i).comap (φ : H →* _)

variable {φ}

/-- If `φ` is an embedding whose range contains a subgroup `U`, every continuous unitary character
of `φ⁻¹(U)` comes from one of `U`. -/
private theorem exists_eq_comp_subgroupComap (hφ : IsEmbedding φ)
    {U : Subgroup (GL (Fin (n + 1)) F)} (hU : U ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (ϑ : U.comap (φ : H →* _) →ₜ* Circle) :
    ∃ χ : U →ₜ* Circle, ϑ = χ.comp (φ.subgroupComap U) := by
  have hbij : Function.Bijective ((φ : H →* GL (Fin (n + 1)) F).subgroupComap U) :=
    ⟨MonoidHom.subgroupComap_injective _ U hφ.injective, fun u ↦
      let ⟨h, hh⟩ := hU u.property
      ⟨⟨h, Subgroup.mem_comap.2 (hh ▸ u.property)⟩, Subtype.ext hh⟩⟩
  let e := MulEquiv.ofBijective _ hbij
  have he : IsInducing e := by
    have hcont : Continuous e := (hφ.continuous.comp continuous_subtypeVal).subtype_mk _
    exact .of_comp hcont continuous_subtypeVal (hφ.isInducing.comp .subtypeVal)
  refine ⟨⟨(ϑ : _ →* Circle).comp e.symm.toMonoidHom,
    ϑ.continuous_toFun.comp (e.toEquiv.toHomeomorphOfIsInducing he).symm.continuous⟩, ?_⟩
  refine ContinuousMonoidHom.ext fun x ↦ congrArg ϑ ?_
  refine (e.symm_apply_apply x).symm.trans (congrArg e.symm (Subtype.ext ?_))
  exact (φ.subgroupComap_apply_coe U x).symm

/-- The pullback of a character of `Uₙ₊₁(F)` is generic exactly when the character is regular. -/
theorem isGeneric_comp_subgroupComap_iff
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    {χ : upperUnitriangularGroup (Fin (n + 1)) F →ₜ* Circle} :
    (SubgroupCharacter.mk _ (χ.comp (φ.subgroupComap _))).IsGeneric
      (fun i : Fin n ↦ (simpleRootSubgroup F i).comap (φ : H →* _)) ↔
      IsRegularChar χ.toMonoidHom := by
  rw [SubgroupCharacter.isGeneric_def, isRegularChar_def]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨c, hc⟩ := mem_simpleRootSubgroup_iff.1 (Subgroup.mem_comap.1 hx)
    refine ⟨c, ?_⟩
    rwa [show transvection i.castSucc_lt_succ c = φ.subgroupComap _ x from
      Subtype.ext ((coe_transvection ..).trans (hc.trans (φ.subgroupComap_apply_coe _ x).symm))]
  · rintro ⟨c, h⟩
    obtain ⟨x, hx⟩ := hU (transvection i.castSucc_lt_succ c).property
    have hmem : x ∈ (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _) :=
      Subgroup.mem_comap.2 (hx ▸ (transvection i.castSucc_lt_succ c).property)
    refine ⟨⟨x, hmem⟩, Subgroup.mem_comap.2 
      (mem_simpleRootSubgroup_iff.2 ⟨c, (coe_transvection ..).symm.trans hx.symm⟩), ?_⟩
    rwa [show transvection i.castSucc_lt_succ c = φ.subgroupComap _ ⟨x, hmem⟩ from
      Subtype.ext (hx.symm.trans (φ.subgroupComap_apply_coe _ ⟨x, hmem⟩).symm)] at h

variable [IsTopologicalRing F] [IsTopologicalGroup H] {ψ : AddChar F Circle}

omit [IsTopologicalRing F] in
/-- **The stabilizer of a generic character in the diagonal torus is the centre.** Let `H` be
embedded in `GLₙ₊₁(F)` with range containing `Uₙ₊₁(F)`. An element of `H` that is diagonal in
`GLₙ₊₁(F)` fixes a generic character of the unitriangular subgroup exactly when it is central. -/
theorem _root_.TauCeti.SubgroupCharacter.smul_mk_eq_self_iff_mem_center
    (hφ : Function.Injective φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    {ϑ : (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _) →ₜ* Circle}
    (hϑ : (SubgroupCharacter.mk _ ϑ).IsGeneric
      (fun i : Fin n ↦ (simpleRootSubgroup F i).comap (φ : H →* _)))
    {g : H} {t : Fin (n + 1) → Fˣ} (hg : φ g = GeneralLinearGroup.diagonal t) :
    g • SubgroupCharacter.mk _ ϑ = SubgroupCharacter.mk _ ϑ ↔ g ∈ Subgroup.center H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hn, h⟩ := SubgroupCharacter.smul_mk_eq_mk_iff.1 h
    have hroot (i : Fin n) : t i.succ = t i.castSucc := by
      by_contra hne
      obtain ⟨x, hx, hx1⟩ := SubgroupCharacter.isGeneric_def.1 hϑ i
      obtain ⟨c, hc⟩ := mem_simpleRootSubgroup_iff.1 (Subgroup.mem_comap.1 hx)
      -- `x` is the commutator of `g` with an element `y` of the same root subgroup
      set r : F := t i.castSucc * ((t i.succ)⁻¹ : Fˣ) with hr
      have hr1 : r - 1 ≠ 0 := fun h0 ↦ hne <| Units.ext <| by
        rw [sub_eq_zero, hr, Units.mul_inv_eq_one] at h0
        exact h0.symm
      have hmem := transvectionUnit_mem_upperUnitriangularGroup i.castSucc_lt_succ (c / (r - 1))
      obtain ⟨y, hy⟩ := hU hmem
      let y' : (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _) :=
        ⟨y, Subgroup.mem_comap.2 (hy ▸ hmem)⟩
      have hy' : φ y = transvectionUnit i.castSucc_lt_succ.ne (c / (r - 1)) := hy
      have hxy : (⟨g * y' * g⁻¹, (Subgroup.mem_normalizer_iff.1 hn y').1 y'.property⟩ :
          (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _)) = x * y' := by
        refine Subtype.ext (hφ ?_)
        simp only [Subgroup.coe_mul, map_mul, map_inv, hg, y', hy']
        rw [diagGL_mul_transvectionUnit_mul_inv, ← show _ = φ x from hc, ← transvectionUnit_add]
        congr 1
        rw [mul_right_comm, ← hr]
        field_simp
        ring
      have := h y'
      rw [hxy, map_mul, mul_eq_right] at this
      exact hx1 this
    have hconst (j : Fin (n + 1)) : t j = t 0 :=
      Fin.induction rfl (fun i hi ↦ (hroot i).trans hi) j
    have hcenter : φ g ∈ Subgroup.center (GL (Fin (n + 1)) F) := by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, hg]
      exact ⟨t 0, by simp [GeneralLinearGroup.coe_diagonal_apply, hconst]⟩
    exact Subgroup.mem_center_iff.2 fun k ↦ hφ (by
      simpa using Subgroup.mem_center_iff.1 hcenter (φ k))
  · refine SubgroupCharacter.smul_mk_eq_mk_iff.2 ⟨Subgroup.center_le_normalizer _ h, fun x ↦ ?_⟩
    exact congrArg ϑ (Subtype.ext (mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.1 h x).symm))

omit [IsTopologicalGroup H] in
private theorem isGeneric_coeff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (a : Fin n → Fˣ) :
    (SubgroupCharacter.mk _ ((adjacentContinuousChar hψ fun i ↦ (a i : F)).comp
      (φ.subgroupComap _))).IsGeneric
        (fun i : Fin n ↦ (simpleRootSubgroup F i).comap (φ : H →* _)) := by
  rw [isGeneric_comp_subgroupComap_iff hU, toMonoidHom_adjacentContinuousChar,
    isRegularChar_adjacentChar_iff (.of_ne_one h1)]
  exact fun i ↦ (a i).ne_zero

/-- The Whittaker datum of `H` given by the character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` with nonzero
coefficients `a`. -/
noncomputable def ofCoeff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (a : Fin n → Fˣ) : OfHom φ :=
  mk _ (isGeneric_coeff hψ h1 hU a)

theorem ofCoeff_def (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (a : Fin n → Fˣ)
    (h : (SubgroupCharacter.mk _ ((adjacentContinuousChar hψ fun i ↦ (a i : F)).comp
      (φ.subgroupComap _))).IsGeneric
        (fun i : Fin n ↦ (simpleRootSubgroup F i).comap (φ : H →* _))) :
    ofCoeff hψ h1 hU a = mk _ h :=
  (rfl)

omit [IsTopologicalGroup H] in
/-- Conjugation by `g ∈ H` with `φ g` upper triangular carries the character with coefficients `a`
to the one with coefficients `b` exactly when `a / b` is the tuple of values of the simple roots
at `φ g`. -/
private theorem forall_conj_eq_iff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    {a b : Fin n → Fˣ} {g : H} (hg : φ g ∈ upperTriangularGroup (Fin (n + 1)) F)
    (hmem : ∀ x : (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _),
      g * x * g⁻¹ ∈ (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _)) :
    (∀ x : (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _),
      (adjacentContinuousChar hψ fun i ↦ (b i : F)).comp (φ.subgroupComap _) ⟨_, hmem x⟩ =
        (adjacentContinuousChar hψ fun i ↦ (a i : F)).comp (φ.subgroupComap _) x) ↔
      UpperTriangularGroup.simpleRootHom F n ⟨φ g, hg⟩ = a / b := by
  have hconj (x : (upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _)) :
      (adjacentContinuousChar hψ fun i ↦ (b i : F)).comp (φ.subgroupComap _) ⟨_, hmem x⟩ =
        adjacentChar ψ (fun i ↦ (b i : F) *
          UpperTriangularGroup.simpleRootHom F n ⟨φ g, hg⟩ i) (φ.subgroupComap _ x) := by
    have hx := Subgroup.mem_comap.1 (hmem x)
    simp only [MonoidHom.coe_ofClass, map_mul, map_inv] at hx
    rw [← adjacentChar_conj ψ _ ⟨φ g, hg⟩ _ (by simpa using hx)]
    refine congrArg (adjacentChar ψ _) (Subtype.ext ?_)
    refine (φ.subgroupComap_apply_coe _ _).trans ?_
    simp [φ.subgroupComap_apply_coe _ x]
  have hsurj : Function.Surjective (φ.subgroupComap (upperUnitriangularGroup (Fin (n + 1)) F)) :=
    fun u ↦ by
      obtain ⟨h, hh⟩ := hU u.property
      exact ⟨⟨h, Subgroup.mem_comap.2 (hh ▸ u.property)⟩, Subtype.ext (by simpa using hh)⟩
  simp only [hconj]
  rw [eq_div_iff_mul_eq', mul_comm, funext_iff]
  constructor
  · intro h i
    have := adjacentChar_injective (.of_ne_one h1) (MonoidHom.ext (hsurj.forall.2 h))
    exact Units.ext (by simpa using congrFun this i)
  · intro h x
    exact congrArg (fun c ↦ adjacentChar ψ c (φ.subgroupComap _ x))
      (funext fun i ↦ by simpa using congrArg Units.val (h i))

/-- Two tuples of coefficients define the same Whittaker datum of `H` exactly when they differ by
the values of the simple roots at an upper-triangular element of `H`. -/
theorem ofCoeff_eq_ofCoeff_iff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    {a b : Fin n → Fˣ} : ofCoeff hψ h1 hU a = ofCoeff hψ h1 hU b ↔
      a / b ∈ simpleRootValues (φ : H →* GL (Fin (n + 1)) F).range := by
  have hnorm : Subgroup.normalizer
      ((upperUnitriangularGroup (Fin (n + 1)) F).comap (φ : H →* _) : Set H) =
      (upperTriangularGroup (Fin (n + 1)) F).comap (φ : H →* _) := by
    rw [← Subgroup.comap_normalizer_eq_of_le_range hU, normalizer_upperUnitriangularGroup]
  rw [ofCoeff, ofCoeff, mk_eq_mk_iff, mem_simpleRootValues_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    have hg' : φ g ∈ upperTriangularGroup (Fin (n + 1)) F := by
      rw [hnorm] at hg
      exact hg
    exact ⟨⟨φ g, hg'⟩, ⟨g, rfl⟩, (forall_conj_eq_iff hψ h1 hU hg' _).1 h⟩
  · rintro ⟨⟨_, hg'⟩, ⟨g, rfl⟩, h⟩
    exact ⟨g, hnorm ▸ hg', (forall_conj_eq_iff hψ h1 hU hg' _).2 h⟩

/-- If every continuous unitary character of `F` is a shift of `ψ`, every Whittaker datum of `H`
is given by coefficients. -/
theorem ofCoeff_surjective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsEmbedding φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range) :
    Function.Surjective (ofCoeff (φ := φ) hψ h1 hU) := by
  intro w
  obtain ⟨ϑ, hϑ, rfl⟩ := exists_eq_mk w
  obtain ⟨χ, rfl⟩ := exists_eq_comp_subgroupComap hφ hU ϑ
  obtain ⟨a, rfl⟩ := exists_eq_adjacentContinuousChar hψ hsurj χ
  have ha := (isRegularChar_adjacentChar_iff (.of_ne_one h1) a).1
    ((isGeneric_comp_subgroupComap_iff hU).1 hϑ)
  exact ⟨fun i ↦ Units.mk0 (a i) (ha i), rfl⟩

/-- **Whittaker data of a group between `Uₙ₊₁(F)` and `GLₙ₊₁(F)`.** Let `H` be embedded in
`GLₙ₊₁(F)` with range containing `Uₙ₊₁(F)`, and let `ψ` be a nontrivial continuous unitary
character of `F` of which all others are shifts. Then the Whittaker data of `H` are the quotient
of `(Fˣ)ⁿ` by the values of the simple roots on the upper-triangular elements of `H`. -/
noncomputable def equivOfIsEmbedding (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsEmbedding φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range) :
    ((Fin n → Fˣ) ⧸ simpleRootValues (φ : H →* GL (Fin (n + 1)) F).range) ≃ OfHom φ :=
  Equiv.ofBijective
    (Quotient.lift (ofCoeff hψ h1 hU) fun a b h ↦ (ofCoeff_eq_ofCoeff_iff hψ h1 hU).2 <| by
      rw [Subgroup.div_mem_comm_iff, div_eq_inv_mul]
      exact QuotientGroup.leftRel_apply.1 h)
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      refine QuotientGroup.eq.2 ?_
      rw [← div_eq_inv_mul, Subgroup.div_mem_comm_iff]
      exact (ofCoeff_eq_ofCoeff_iff hψ h1 hU).1 h,
    fun w ↦ let ⟨a, ha⟩ := ofCoeff_surjective hψ h1 hsurj hφ hU w; ⟨a, ha⟩⟩

@[simp]
theorem equivOfIsEmbedding_mk (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hφ : IsEmbedding φ)
    (hU : upperUnitriangularGroup (Fin (n + 1)) F ≤ (φ : H →* GL (Fin (n + 1)) F).range)
    (a : Fin n → Fˣ) :
    equivOfIsEmbedding hψ h1 hsurj hφ hU a = ofCoeff hψ h1 hU a :=
  (rfl)

end WhittakerDatum

end TauCeti
