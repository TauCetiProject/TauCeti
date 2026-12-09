/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Ideal.Operations

/-!
# Simple modules of order prime to `p` lift to simple lattices

Let `O` be a complete discrete valuation ring of characteristic zero, with residue field `k` of
characteristic `p` and fraction field `K`, and let `H` be a finite group of order prime to `p`.
Every simple `k[H]`-module `T`, finite over `k`, is the reduction of a representation of `H` on a
free `O`-module of finite rank whose generic fibre is simple over `K[H]`.

The proof lifts `T` as a projective module. By Maschke's theorem `k[H]` is semisimple, so `T` is a
projective `k[H]`-module, and the lifting theory of projective modules along `O[H] → k[H]`
(`TauCeti.exists_projective_reduction_residue_of_projective`) provides a finitely generated
projective `O[H]`-module `X` with `X ⧸ ϖ X ≃ T`. As an `O`-module, `X` is a submodule of a
finite free module over the principal ideal domain `O`, hence free of finite rank, and its reduction
`k ⊗_O X` is `T`.

The generic fibre `K ⊗_O X` is simple by a lattice argument which uses neither projectivity nor
the order of `H`: for an `H`-stable subspace `N` of `K ⊗_O X`, the `O`-lattice `L` of the
`x ∈ X` with `1 ⊗ x ∈ N` is `H`-stable and saturated (`ϖ x ∈ L` forces `x ∈ L`). Its
image in the simple module `X ⧸ ϖ X ≃ T` is `0` or everything. In the first case `L = ϖ L`, so
`L = 0` by Nakayama's lemma and then `N = 0`, since every vector of `K ⊗_O X` has a nonzero
multiple in `1 ⊗ X`. In the second case `L + ϖ X = X`, so `L = X` by Nakayama's lemma, and then
`N` contains `1 ⊗ X`, which spans `K ⊗_O X`.

## Main results

* `exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange`:
  a simple `k[H]`-module, for `H` of order prime to `p`, is the reduction of a representation of
  `H` on a free `O`-module of finite rank with simple generic fibre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.5 and §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.4.
-/

public section

open scoped MonoidAlgebra

universe u

section GenericFibre

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {H : Type u}
  [Monoid H] {W : Type u} [AddCommGroup W] [Module O W]

/-- A torsion-free module embeds in its generic fibre: `x ↦ 1 ⊗ x` is injective. -/
private theorem mk_fractionRing_injective [Module.IsTorsionFree O W] :
    Function.Injective (TensorProduct.mk O (FractionRing O) W 1) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors O)
      (f := TensorProduct.mk O (FractionRing O) W 1)).mp hx
    rw [Submonoid.smul_def] at hs
    exact (smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.coe_ne_zero s)

/-- Every vector of the generic fibre `K ⊗_O W` has a nonzero multiple in `1 ⊗ W`, so a subspace
of `K ⊗_O W` meeting `1 ⊗ W` only in `0` is zero. -/
private theorem eq_bot_of_comap_mk_eq_bot
    {N : Submodule (FractionRing O) (TensorProduct O (FractionRing O) W)}
    (hN : (N.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1) = ⊥) :
    N = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  obtain ⟨⟨x, s⟩, hxs⟩ :=
    IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O (FractionRing O) W 1) v
  rw [Submonoid.smul_def, ← algebraMap_smul (FractionRing O)] at hxs
  have hx : x ∈ (N.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1) := by
    change _ ∈ N
    rw [← hxs]
    exact N.smul_mem _ hv
  rw [hN, Submodule.mem_bot] at hx
  rw [hx, map_zero] at hxs
  exact (smul_eq_zero.mp hxs).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property)

/-- **A lattice with simple reduction has a simple generic fibre.** Let `ρ` be a representation of
`H` on a nonzero finitely generated torsion-free module `W` over a discrete valuation ring `O`
with uniformizer `ϖ`, such that every `H`-stable submodule of `W` reduces to `0` or to all of
`W ⧸ ϖ W`. Then the base change of `ρ` to the fraction field of `O` is irreducible. -/
private theorem isIrreducible_baseChange_fractionRing [Module.Finite O W]
    [Module.IsTorsionFree O W] [Nontrivial W] (ρ : Representation O H W) {ϖ : O}
    (hϖ : Irreducible ϖ)
    (h : ∀ L : Submodule O W, (∀ g, ∀ x ∈ L, ρ g x ∈ L) →
      L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤) :
    (Representation.baseChange (FractionRing O) ρ).IsIrreducible := by
  have hJ : Ideal.span {ϖ} ≤ Ring.jacobson O := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hϖ.maximalIdeal_eq]
  have hK {r : O} (hr : r ≠ 0) : algebraMap O (FractionRing O) r ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
  have : Nontrivial (Subrepresentation (Representation.baseChange (FractionRing O) ρ)) := by
    -- `1 ⊗ x₀` is a nonzero vector, as `W` is torsion-free.
    refine ⟨⊥, ⊤, fun h0 ↦ hx₀ (mk_fractionRing_injective (O := O) ?_)⟩
    have hmem : (1 : FractionRing O) ⊗ₜ[O] x₀ ∈
        (⊤ : Subrepresentation (Representation.baseChange (FractionRing O) ρ)) :=
      Submodule.mem_top (R := FractionRing O)
    rw [← h0] at hmem
    rw [map_zero]
    exact (Submodule.mem_bot _).mp hmem
  refine ⟨fun N ↦ ?_⟩
  -- The lattice of the `x` with `1 ⊗ x ∈ N`: it is `H`-stable and saturated.
  let L : Submodule O W :=
    (N.toSubmodule.restrictScalars O).comap (TensorProduct.mk O (FractionRing O) W 1)
  have hL : ∀ g, ∀ x ∈ L, ρ g x ∈ L := fun g x hx ↦ by
    change (1 : FractionRing O) ⊗ₜ[O] ρ g x ∈ N.toSubmodule
    simpa using N.apply_mem_toSubmodule g (v := (1 : FractionRing O) ⊗ₜ[O] x) hx
  have hsat (y : W) (hy : ϖ • y ∈ L) : y ∈ L := by
    have h1 : algebraMap O (FractionRing O) ϖ • ((1 : FractionRing O) ⊗ₜ[O] y) ∈
        N.toSubmodule := by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact hy
    have := N.toSubmodule.smul_mem (algebraMap O (FractionRing O) ϖ)⁻¹ h1
    rwa [inv_smul_smul₀ (hK hϖ.ne_zero)] at this
  rcases h L hL with hle | htop
  · -- `L = ϖ L`, so `L = 0` by Nakayama, and then `N = 0`.
    have hL0 : L = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson _ L
      (IsNoetherian.noetherian L) (fun x hx ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp (hle hx)
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) (hsat y hx)) hJ
    exact Or.inl (Subrepresentation.toSubmodule_injective (eq_bot_of_comap_mk_eq_bot hL0))
  · -- `L + ϖ W = W`, so `L = W` by Nakayama, and `1 ⊗ W` spans the generic fibre.
    have hWL : (⊤ : Submodule O W) ≤ L :=
      Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hJ htop.ge
    refine Or.inr (Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_iff'.mpr fun v ↦ ?_))
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact N.toSubmodule.smul_mem a (hWL Submodule.mem_top)
    | add v w hv hw => exact N.toSubmodule.add_mem hv hw

end GenericFibre

section Reduction

variable {O : Type u} [CommRing O] [IsLocalRing O] {H : Type u} [Monoid H]
  {X : Type u} [AddCommGroup X] [Module O X] [Module O[H] X] [IsScalarTower O O[H] X]
  {T : Type u} [AddCommGroup T] [Module (IsLocalRing.ResidueField O) T]
  [Module (IsLocalRing.ResidueField O)[H] T]
  [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T]
  (f : X →ₛₗ[MonoidAlgebra.mapRingHom H (IsLocalRing.residue O)] T)

/-- A reduction map is semilinear along the residue map `O → k`. -/
private theorem map_smul_residue (r : O) (x : X) :
    f (r • x) = IsLocalRing.residue O r • f x := by
  rw [← algebraMap_smul O[H] r x, f.map_smulₛₗ, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, MonoidAlgebra.mapRingHom_single, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact algebraMap_smul (IsLocalRing.ResidueField O)[H] (IsLocalRing.residue O r) (f x)

omit [Module O X] [IsScalarTower O O[H] X] [Module (IsLocalRing.ResidueField O) T]
  [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T] in
/-- A reduction map is equivariant. -/
private theorem map_single_one_smul (g : H) (x : X) :
    f (MonoidAlgebra.single g (1 : O) • x) =
      MonoidAlgebra.single g (1 : IsLocalRing.ResidueField O) • f x := by
  rw [f.map_smulₛₗ, MonoidAlgebra.mapRingHom_single, map_one]

variable {f} {ϖ : O} (hf : Function.Surjective f)
  (hfker : ∀ x, f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X))

include hfker in
/-- An `H`-stable submodule of a lattice `X` whose reduction `X ⧸ ϖ X ≃ T` is simple reduces to
`0` or to all of `T`. -/
private theorem le_or_sup_eq_top_of_reduction [IsSimpleModule (IsLocalRing.ResidueField O)[H] T]
    (L : Submodule O X)
    (hL : ∀ g, ∀ x ∈ L, Representation.ofModule' (k := O) (G := H) X g x ∈ L) :
    L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤ := by
  -- The image of `L` is a subrepresentation of `T`.
  let M : Subrepresentation
      (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) :=
    { toSubmodule :=
        { carrier := f '' L
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, L.add_mem hx hy, map_add f x y⟩
          zero_mem' := ⟨0, L.zero_mem, map_zero f⟩
          smul_mem' := by
            rintro a _ ⟨x, hx, rfl⟩
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
            exact ⟨r • x, L.smul_mem r hx, map_smul_residue f r x⟩ }
      apply_mem_toSubmodule := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, hL g x hx, map_single_one_smul f g x⟩ }
  have hT := (TauCeti.Representation.isIrreducible_ofModule'_iff
    (k := IsLocalRing.ResidueField O) (G := H) T).mpr inferInstance
  rcases hT.eq_bot_or_eq_top M with h0 | h1
  · refine Or.inl fun x hx ↦ (hfker x).mp ?_
    have hxM : f x ∈ M := ⟨x, hx, rfl⟩
    rw [h0] at hxM
    exact (Submodule.mem_bot _).mp hxM
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hxM : f x ∈ M := by
      rw [h1]
      exact Submodule.mem_top
    obtain ⟨l, hl, hlx⟩ : f x ∈ f '' L := hxM
    exact Submodule.mem_sup.mpr ⟨l, hl, x - l,
      (hfker _).mp (by rw [map_sub, hlx, sub_self]), add_sub_cancel l x⟩

include hf hfker in
/-- **The reduction of the lattice is `T`.** The base change `k ⊗_O X` of the representation read
off `X` is equivalent to the representation read off `T`, through the map
`a ⊗ x ↦ a • f x`. -/
private noncomputable def baseChangeEquivOfReduction (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) :
    (Representation.baseChange (IsLocalRing.ResidueField O)
      (Representation.ofModule' (k := O) (G := H) X)).Equiv
      (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) :=
  letI : Module O T := Module.compHom T (algebraMap O (IsLocalRing.ResidueField O))
  haveI : IsScalarTower O (IsLocalRing.ResidueField O) T := IsScalarTower.of_compHom _ _ _
  let fO : X →ₗ[O] T :=
    { toFun := f, map_add' := map_add f, map_smul' := map_smul_residue f }
  have hfO := (LinearMap.isIntertwiningMap_liftBaseChange_iff
    (Representation.ofModule' (k := O) (G := H) X)
    (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) fO).mpr
    fun g x ↦ map_single_one_smul f g x
  .mk (LinearEquiv.ofBijective (fO.liftBaseChange _) ⟨(injective_iff_map_eq_zero _).mpr
    fun z hz ↦ by
      obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective _ _ _ IsLocalRing.residue_surjective z
      rw [TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul] at hz
      obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp ((hfker x).mp hz)
      rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff ϖ).mpr hϖ,
        TensorProduct.zero_tmul],
    fun t ↦ by
      obtain ⟨x, rfl⟩ := hf t
      exact ⟨1 ⊗ₜ x, by rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩⟩)
    fun g ↦ LinearMap.ext (hfO.isIntertwining g)

end Reduction

/-- **A simple module of order prime to `p` lifts to a simple lattice.** Let `O` be a complete
discrete valuation ring of characteristic zero, with residue field `k` of characteristic `p` and
fraction field `K`, and let `H` be a finite group of order prime to `p`. Every simple
`k[H]`-module `T`, finite over `k`, is the reduction of a representation `ρ` of `H` on a free
`O`-module `W` of finite rank, whose generic fibre `K ⊗_O W` is a simple `K[H]`-module: the
reduction `k ⊗_O W` is linearly equivalent to `T` over `k[H]`.

The lattice is a projective lift of `T`, which is projective by Maschke's theorem; that its generic
fibre is simple only uses that its reduction is simple. -/
theorem exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    {H : Type u} [Group H] [Finite H] (hpH : ¬ p ∣ Nat.card H)
    (T : Type u) [AddCommGroup T] [Module (IsLocalRing.ResidueField O) T]
    [Module (IsLocalRing.ResidueField O)[H] T]
    [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T]
    [IsSimpleModule (IsLocalRing.ResidueField O)[H] T]
    [Module.Finite (IsLocalRing.ResidueField O) T] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module O W) (ρ : Representation O H W),
      Module.Free O W ∧ Module.Finite O W ∧
      IsSimpleModule (FractionRing O)[H]
        (Representation.baseChange (FractionRing O) ρ).asModule ∧
      Nonempty ((Representation.baseChange (IsLocalRing.ResidueField O) ρ).asModule
        ≃ₗ[(IsLocalRing.ResidueField O)[H]] T) := by
  -- By Maschke's theorem, `T` is a projective `k[H]`-module, so it lifts to `O[H]`.
  have : NeZero (Nat.card H : IsLocalRing.ResidueField O) :=
    ⟨fun h ↦ hpH ((CharP.cast_eq_zero_iff _ p _).mp h)⟩
  have : Module.Finite (IsLocalRing.ResidueField O)[H] T :=
    .of_restrictScalars_finite (IsLocalRing.ResidueField O) _ T
  have := Module.projective_of_isSemisimpleRing (IsLocalRing.ResidueField O)[H] T
  obtain ⟨n, X, hXf, -, f, hf, hfker⟩ :=
    TauCeti.exists_projective_reduction_residue_of_projective (O := O) (G := H) (Y := T)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hfker' (x : X) : f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X) := by
    rw [hfker, TauCeti.MonoidAlgebra.ker_mapRingHom_eq_span_algebraMap
        (by rw [IsLocalRing.ker_residue, hϖ.maximalIdeal_eq]),
      Submodule.mem_span_algebraMap_smul_iff, Submodule.mem_span_singleton_smul_top_iff]
    simp
  have : Module.Finite O X := .trans O[H] X
  have := IsSimpleModule.nontrivial (IsLocalRing.ResidueField O)[H] T
  have : Nontrivial X := hf.nontrivial
  refine ⟨X, inferInstance, inferInstance, Representation.ofModule' (k := O) (G := H) X,
    inferInstance, inferInstance, ?_, ⟨?_⟩⟩
  · rw [← Representation.irreducible_iff_isSimpleModule_asModule]
    exact isIrreducible_baseChange_fractionRing _ hϖ (le_or_sup_eq_top_of_reduction hfker')
  · exact (TauCeti.Representation.asModuleLinearEquivOfEquiv (baseChangeEquivOfReduction hf hfker'
      ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit))).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv T)
