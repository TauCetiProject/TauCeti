/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.LocalizedModule.Lift
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Lattices with equivalent localizations

Let `ρ` and `σ` be representations of a monoid `G` on finitely generated `R`-modules `V` and `W`,
and let `A` be the localization of `R` at a submonoid `S` whose elements act injectively on `V`
and on `W`. If the scalar extensions `A ⊗[R] V` and `A ⊗[R] W` are equivalent representations,
then `V` and `W` are equivalent up to a scalar of `S`: there are intertwining maps `f : V → W` and
`f' : W → V` and an `s ∈ S` with `f' ∘ f = s • id` and `f ∘ f' = s • id`.

The maps are obtained by clearing denominators. The equivalence `e` restricted to `V ⊆ A ⊗[R] V`
takes values with denominators in `S`, and because `V` is finitely generated a single `s ∈ S`
clears all of them (`Module.Finite.exists_lift_of_isLocalizedModule_of_injective`), so that
`s • e` maps `V` into `W`. Intertwining is inherited from `e`, since `W` embeds in `A ⊗[R] W`.

For representations over `ℤ`, with `S` the nonzero integers and `A = ℚ`, this says that two
representations on finitely generated torsion-free `ℤ`-modules with equivalent
rationalizations are related by an injective intertwining map with finite cokernel. This is the
lattice input to the comparison of the reductions modulo a prime `ℓ` of two `ℤ[G]`-lattices
with isomorphic rationalizations: the reductions need not be isomorphic, but the finite-index
embedding forces their classes in the Grothendieck group of `𝔽_ℓ[G]` to agree.

Lattices with equivalent localizations arise inside a single representation. A
finite-dimensional representation `ρ` of a finite group `G` over the fraction field `K` of `O`
contains a `G`-stable full `O`-lattice: the `O`-span of the translates of a `K`-basis
(`TauCeti.exists_isFullLattice_subrepresentation`). A `G`-stable free full lattice `L` recovers
`ρ` by scalar extension, `K ⊗_O L ≃ ρ` (`Subrepresentation.rationalizationEquiv`, the equivariant
form of `Submodule.rationalizationEquiv`).

## Main results

* `Representation.Equiv.exists_intertwiningMap_comp_eq_smul`: representations on `S`-torsion-free
  finitely generated modules with equivalent localizations are equivalent up to a scalar of `S`.
* `Representation.Equiv.exists_injective_finite_quotient_range`: two representations on finitely
  generated torsion-free `ℤ`-modules with equivalent rationalizations admit an injective
  intertwining map from one to the other with finite cokernel.
* `Subrepresentation.rationalizationEquiv`: a `G`-stable free full lattice `L` satisfies
  `K ⊗_O L ≃ ρ` as representations.
* `TauCeti.exists_isFullLattice_subrepresentation`: a finite-dimensional representation of a
  finite group over the fraction field contains a `G`-stable full lattice.
* `Representation.exists_nonempty_equiv_baseChange`: over a principal ideal domain `O`, such a
  representation is the base change of a representation on some `O ^ n`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  §VII.3, (7.3.3).
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, Lemma 2.12.
-/

public section

namespace Representation.Equiv

open _root_.TensorProduct

section Localization

variable {R : Type*} [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A]
  {G : Type*} [Monoid G] {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

/-- Two representations on finitely generated modules on which `S` acts injectively, whose
scalar extensions to the localization `A` of `R` at `S` are equivalent, are equivalent up to a
scalar of `S`: there are intertwining maps `f : V → W` and `f' : W → V` and `s ∈ S` with
`f' ∘ f = s • id` and `f ∘ f' = s • id`. -/
theorem exists_intertwiningMap_comp_eq_smul
    (e : (Representation.baseChange A ρ).Equiv (Representation.baseChange A σ))
    (S : Submonoid R) [IsLocalization S A] [Module.Finite R V] [Module.Finite R W]
    (hV : ∀ s : S, IsSMulRegular V (s : R)) (hW : ∀ s : S, IsSMulRegular W (s : R)) :
    ∃ (f : ρ.IntertwiningMap σ) (f' : σ.IntertwiningMap ρ) (s : S),
      (∀ v, f' (f v) = (s : R) • v) ∧ ∀ w, f (f' w) = (s : R) • w := by
  set iV := TensorProduct.mk R A V 1
  set iW := TensorProduct.mk R A W 1
  have hiV : Function.Injective iV := (IsLocalizedModule.injective_iff_isRegular S iV).mpr hV
  have hiW : Function.Injective iW := (IsLocalizedModule.injective_iff_isRegular S iW).mpr hW
  -- Clear the denominators of `e` on `V` and of `e.symm` on `W`.
  have : IsLocalizedModule S (iV.restrictScalars R) := inferInstanceAs (IsLocalizedModule S iV)
  have : IsLocalizedModule S (iW.restrictScalars R) := inferInstanceAs (IsLocalizedModule S iW)
  obtain ⟨h, s, hh⟩ := Module.Finite.exists_lift_of_isLocalizedModule_of_injective S hiW
    (e.toLinearMap.restrictScalars R ∘ₗ iV)
  obtain ⟨h', t, hh'⟩ := Module.Finite.exists_lift_of_isLocalizedModule_of_injective S hiV
    (e.symm.toLinearMap.restrictScalars R ∘ₗ iW)
  replace hh (v : V) : iW (h v) = (s : R) • e (iV v) := by
    simpa [Submonoid.smul_def] using congr($hh v)
  replace hh' (w : W) : iV (h' w) = (t : R) • e.symm (iW w) := by
    simpa [Submonoid.smul_def] using congr($hh' w)
  -- The inclusions `V → A ⊗[R] V` and `W → A ⊗[R] W` are equivariant.
  have hρ (g : G) (v : V) : iV (ρ g v) = Representation.baseChange A ρ g (iV v) := by
    simp [iV]
  have hσ (g : G) (w : W) : iW (σ g w) = Representation.baseChange A σ g (iW w) := by
    simp [iW]
  have he (g : G) (x : A ⊗[R] V) : e (Representation.baseChange A ρ g x) =
      Representation.baseChange A σ g (e x) := by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have he' (g : G) (y : A ⊗[R] W) : e.symm (Representation.baseChange A σ g y) =
      Representation.baseChange A ρ g (e.symm y) := by
    simpa using Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g y
  have hint (g : G) (v : V) : h (ρ g v) = σ g (h v) := hiW <| by
    rw [hh, hσ, hh, hρ, he]
    simp [LinearMap.map_smul_of_tower]
  have hint' (g : G) (w : W) : h' (σ g w) = ρ g (h' w) := hiV <| by
    rw [hh', hρ, hh', hσ, he']
    simp [LinearMap.map_smul_of_tower]
  have hcomp (v : V) : h' (h v) = ((s * t : S) : R) • v := hiV <| by
    rw [hh', hh]
    simp [LinearMapClass.map_smul_of_tower e.symm, mul_smul, smul_comm (t : R) (s : R)]
  have hcomp' (w : W) : h (h' w) = ((s * t : S) : R) • w := hiW <| by
    rw [hh, hh']
    simp [LinearMapClass.map_smul_of_tower e, mul_smul]
  exact ⟨⟨h, fun g ↦ LinearMap.ext (hint g)⟩, ⟨h', fun g ↦ LinearMap.ext (hint' g)⟩, s * t,
    by simpa using hcomp, by simpa using hcomp'⟩

end Localization

section Int

/-- Two representations of `G` on finitely generated torsion-free `ℤ`-modules whose
rationalizations `ℚ ⊗[ℤ] V` and `ℚ ⊗[ℤ] W` are equivalent admit an injective intertwining map
`V → W` with finite cokernel. -/
theorem exists_injective_finite_quotient_range {G : Type*} [Monoid G]
    {V W : Type*} [AddCommGroup V] [Module ℤ V] [Module.Finite ℤ V] [Module.IsTorsionFree ℤ V]
    [AddCommGroup W] [Module ℤ W] [Module.Finite ℤ W] [Module.IsTorsionFree ℤ W]
    {ρ : Representation ℤ G V} {σ : Representation ℤ G W}
    (e : (Representation.baseChange ℚ ρ).Equiv (Representation.baseChange ℚ σ)) :
    ∃ f : ρ.IntertwiningMap σ, Function.Injective f ∧
      Finite (W ⧸ LinearMap.range f.toLinearMap) := by
  obtain ⟨f, f', s, hf'f, hff'⟩ := e.exists_intertwiningMap_comp_eq_smul (nonZeroDivisors ℤ)
    (fun s ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero s))
    fun s ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero s)
  refine ⟨f, fun a b hab ↦ IsSMulRegular.of_ne_zero (nonZeroDivisors.coe_ne_zero s)
    (by simpa only [hf'f] using congrArg f' hab), ?_⟩
  -- `Module.finite_of_fg_torsion` is stated for the canonical `ℤ`-module structure
  obtain rfl := Subsingleton.elim ‹Module ℤ W› (AddCommGroup.toIntModule W)
  refine Module.finite_of_fg_torsion _ fun q ↦ ?_
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
  -- `s • w = f (f' w)` lies in the range of `f`.
  refine ⟨s, ?_⟩
  rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hff']
  exact ⟨f' w, rfl⟩

end Int

end Representation.Equiv

/-! ### Stable lattices in a representation over a fraction field -/

section StableLattice

open _root_.TensorProduct

variable {O G : Type*} [CommRing O] [Monoid G]

section Rationalization

variable {K : Type*} [CommRing K] [Algebra O K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module O V] [IsScalarTower O K V]

/-- **A stable full lattice recovers the representation.** For a `G`-stable free full lattice
`L` in a representation `ρ` over `K`, the rationalization `K ⊗_O L ≃ V`, `a ⊗ v ↦ a • v`
(`Submodule.rationalizationEquiv`), is an equivalence of representations. -/
noncomputable def Subrepresentation.rationalizationEquiv
    {ρ : Representation K G V} (L : Subrepresentation (ρ.restrictScalars O))
    [Module.Free O L.toSubmodule] [L.toSubmodule.IsFullLattice K] :
    (L.toRepresentation.baseChange K).Equiv ρ :=
  .mk (Submodule.rationalizationEquiv L.toSubmodule) fun g ↦
    TensorProduct.AlgebraTensorModule.ext fun a v ↦ by simp [Representation.baseChange_apply]

/-- The rationalization of a stable lattice sends a pure tensor to scalar multiplication of the
embedded lattice vector. -/
@[simp]
theorem Subrepresentation.rationalizationEquiv_tmul
    {ρ : Representation K G V} (L : Subrepresentation (ρ.restrictScalars O))
    [Module.Free O L.toSubmodule] [L.toSubmodule.IsFullLattice K] (a : K) (v : L.toSubmodule) :
    L.rationalizationEquiv (a ⊗ₜ[O] v) = a • (v : V) := by
  simp [Subrepresentation.rationalizationEquiv]

/-- The inverse rationalization of a stable lattice sends a lattice vector to `1 ⊗ v`. -/
@[simp]
theorem Subrepresentation.rationalizationEquiv_symm_coe
    {ρ : Representation K G V} (L : Subrepresentation (ρ.restrictScalars O))
    [Module.Free O L.toSubmodule] [L.toSubmodule.IsFullLattice K] (v : L.toSubmodule) :
    L.rationalizationEquiv.symm (v : V) = 1 ⊗ₜ[O] v :=
  Submodule.rationalizationEquiv_symm_coe L.toSubmodule v

end Rationalization

/-- **Existence of stable lattices.** A finite-dimensional representation `ρ` of a finite group
(or monoid) over the fraction field `K` of `O` contains a `G`-stable full `O`-lattice: the
`O`-span of the translates `ρ g bᵢ` of a `K`-basis `(bᵢ)`. -/
theorem TauCeti.exists_isFullLattice_subrepresentation (K : Type*) [Field K] [Algebra O K]
    [IsFractionRing O K] [Finite G] {V : Type*} [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    ∃ L : Subrepresentation (ρ.restrictScalars O), L.toSubmodule.IsFullLattice K := by
  let b := Module.finBasis K V
  let L : Submodule O V := Submodule.span O (Set.range fun p : G × Fin _ ↦ ρ p.1 (b p.2))
  have hstab (g : G) : L ≤ L.comap ((ρ g).restrictScalars O) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨h, i⟩, rfl⟩
    refine Submodule.subset_span ⟨(g * h, i), ?_⟩
    simp
  refine ⟨⟨L, fun g _ hv ↦ by rw [Representation.restrictScalars_apply]; exact hstab g hv⟩, ?_⟩
  refine Submodule.isFullLattice_span (Set.finite_range _)
    (top_le_iff.mp (b.span_eq ▸ Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨(1, i), by simp⟩

variable (O) in
/-- **Representations over a fraction field are defined over a principal ideal domain.** A
finite-dimensional representation `ρ` of a finite group (or monoid) over the fraction field `K` of
the principal ideal domain `O` is equivalent to the base change of a representation on a finite free
`O`-module, given by a basis of a stable lattice. -/
theorem Representation.exists_nonempty_equiv_baseChange [IsDomain O] [IsPrincipalIdealRing O]
    {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [Finite G] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    ∃ (n : ℕ) (τ : Representation O G (Fin n → O)), Nonempty ((τ.baseChange K).Equiv ρ) := by
  let _ : Module O V := Module.compHom V (algebraMap O K)
  have : IsScalarTower O K V := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨L, hL⟩ := TauCeti.exists_isFullLattice_subrepresentation (O := O) K ρ
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K _
  let E := L.toRepresentation.transportEquiv (Module.finBasis O L.toSubmodule).equivFun
  exact ⟨_, _, ⟨(E.symm.baseChange K).trans L.rationalizationEquiv⟩⟩

section StableLatticeChoice

variable {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K] {G : Type*} [Monoid G]
  [Finite G] {V : Type*} [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [FiniteDimensional K V]

/-- A choice of `G`-stable full `O`-lattice in a finite-dimensional representation over `K`,
from `TauCeti.exists_isFullLattice_subrepresentation`. The representation is unbundled, with
its `O`-module structure and scalar tower as independent instance arguments, matching
`TauCeti.exists_isFullLattice_subrepresentation`: the lattice can therefore be taken in a
representation whose carrier already carries an `O`-module structure (for example `K` itself
via `Algebra.toModule`, or a tensor product via `TensorProduct.leftModule`). -/
noncomputable def Representation.stableLattice (ρ : Representation K G V) :
    Subrepresentation (ρ.restrictScalars O) :=
  Classical.choose (TauCeti.exists_isFullLattice_subrepresentation (O := O) K ρ)

/-- The chosen stable lattice is a full lattice. -/
instance Representation.stableLattice_isFullLattice (ρ : Representation K G V) :
    Submodule.IsFullLattice (R := O) K (Representation.stableLattice ρ).toSubmodule :=
  Classical.choose_spec (TauCeti.exists_isFullLattice_subrepresentation (O := O) K ρ)

end StableLatticeChoice

section FullLatticeProd

variable {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K] {G : Type*} [Monoid G]
  {V W : Type*} [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
  {ρ : Representation K G V} {σ : Representation K G W}

/-- The product of two full lattices is a full lattice. -/
instance Subrepresentation.isFullLattice_prod
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O))
    [Lρ.toSubmodule.IsFullLattice K] [Lσ.toSubmodule.IsFullLattice K] :
    (Lρ.prod Lσ).toSubmodule.IsFullLattice K := by
  rw [Subrepresentation.toSubmodule_prod]
  exact inferInstance

end FullLatticeProd

universe u in
/-- **A finite-dimensional representation admits a free finite lattice on a separate
carrier.** For a finite-dimensional representation `ρ` of a finite monoid `G` over the
fraction field `K` of a principal ideal domain `O`, there is a finite free `O`-module `L`
carrying a representation `ρL` of `G` whose scalar extension to `K` is equivalent to `ρ`:
take a `G`-stable full lattice in `ρ` (`TauCeti.exists_isFullLattice_subrepresentation`) and
use its own carrier, which recovers `ρ` by `Subrepresentation.rationalizationEquiv`.

Ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), Apache 2.0. -/
theorem TauCeti.exists_free_lattice_equiv [IsDomain O] [IsPrincipalIdealRing O]
    {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [Finite G]
    {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module O L) (_ : Module.Finite O L)
      (_ : Module.Free O L) (_ : Module.IsTorsionFree O L) (ρL : Representation O G L),
      Nonempty ((Representation.baseChange K ρL).Equiv ρ) := by
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let L := Representation.stableLattice (O := O) ρ
  have : L.toSubmodule.IsFullLattice K := Representation.stableLattice_isFullLattice ρ
  have : Module.IsTorsionFree O V := .trans_faithfulSMul O K V
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K L.toSubmodule
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K L.toSubmodule
  exact ⟨L.toSubmodule, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, L.toRepresentation, ⟨L.rationalizationEquiv⟩⟩

end StableLattice
