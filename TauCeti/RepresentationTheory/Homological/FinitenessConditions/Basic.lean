/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# The finiteness types `FP_n`, `FP` and `FL` of a group

Let `G` be a group and `R` a commutative ring. How economically the trivial module `R` can be
resolved over the group ring `R[G]` measures the finiteness of `G`:

* `G` is *of type `FP_n` over `R`*, for `n ∈ ℕ∞`, when `R` is `n`-pseudocoherent over `R[G]`: it has
  a resolution `⋯ → F₁ → F₀ → R → 0` by finitely generated free `R[G]`-modules which is exact at
  `R, F₀, …, F_{n-1}`. Type `FP_∞` is type `FP_⊤`.
* `G` is *of type `FP` over `R`* when `R` has a resolution of finite length by finitely generated
  projective `R[G]`-modules.
* `G` is *of type `FL` over `R`* when `R` has a resolution of finite length by finitely generated
  free `R[G]`-modules.

The index of `FP_n` is that of pseudocoherence: every group is of type `FP_0`, since `R` is a
cyclic `R[G]`-module, and type `FP_1` says that `R` is finitely presented over `R[G]`. These types
are the finiteness conditions of the homological theory of groups, in which `Hᵏ(G, M)` is
`Ext^k_{R[G]}(R, M)`: finiteness of a resolution of `R` is finiteness of the complexes computing
group cohomology.

This file defines the three types, proves the implications `FL ⇒ FP ⇒ FP_∞ ⇒ FP_n ⇒ FP_m` for
`m ≤ n`, their invariance under isomorphisms of groups, and the characterization of type `FP` by
type `FP_∞` and finite projective dimension. It also gives the basic examples: the trivial group,
every group over the zero ring, and an infinite cyclic group are of type `FL`; a finite group is of
type `FP_∞` over every noetherian ring, and of type `FP` over every ring in which its order is
invertible.

## Main definitions

* `TauCeti.IsOfTypeFPn R G n`: `G` is of type `FP_n` over `R`.
* `TauCeti.IsOfTypeFP R G`: `G` is of type `FP` over `R`.
* `TauCeti.IsOfTypeFL R G`: `G` is of type `FL` over `R`.

## Main results

* `TauCeti.isOfTypeFPn_zero`: every group is of type `FP_0`.
* `TauCeti.isOfTypeFPn_top_iff`: type `FP_∞` is type `FP_n` for every `n : ℕ`.
* `TauCeti.IsOfTypeFL.isOfTypeFP`, `TauCeti.IsOfTypeFP.isOfTypeFPn`: type `FL` implies type `FP`,
  which implies type `FP_n` for every `n`.
* `TauCeti.isOfTypeFP_iff_isOfTypeFPn_top_and_hasProjectiveDimensionLE`: type `FP` is type `FP_∞`
  together with finite projective dimension of the trivial module.
* `TauCeti.IsOfTypeFPn.of_mulEquiv`, `TauCeti.IsOfTypeFP.of_mulEquiv`,
  `TauCeti.IsOfTypeFL.of_mulEquiv`: the types are invariant under isomorphisms of groups.
* `TauCeti.isOfTypeFL_of_subsingleton`, `TauCeti.isOfTypeFL_of_subsingleton_ring`,
  `TauCeti.isOfTypeFL_of_forall_mem_zpowers`: the trivial group, every group over the zero ring,
  and an infinite cyclic group are of type `FL`; in particular `ℤ` is
  (`TauCeti.isOfTypeFL_multiplicative_int`).
* `TauCeti.isOfTypeFPn_top_of_finite`: a finite group is of type `FP_∞` over a noetherian ring.
* `TauCeti.isOfTypeFP_of_invertible`: a finite group whose order is invertible in `R` is of type
  `FP` over `R`.

## References

* R. Bieri and B. Eckmann, *Finiteness properties of duality groups*, Comment. Math. Helv. 49
  (1974), §3.3.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter I, §4 and Chapter VIII, §§4–6.
-/

public section

open LinearMap

namespace TauCeti

universe u

section Definitions

variable (R G : Type u) [CommRing R] [Group G]

/-- `G` is *of type `FP_n` over `R`*, for `n ∈ ℕ∞`: the trivial module `R` is `n`-pseudocoherent
over the group ring `R[G]`. For `n : ℕ` this says that `R` has a resolution
`⋯ → F₁ → F₀ → R → 0` by finitely generated free `R[G]`-modules which is exact at
`R, F₀, …, F_{n-1}`. So type `FP_0` holds for every group (`TauCeti.isOfTypeFPn_zero`), type
`FP_1` says that `R` is finitely presented over `R[G]`, and type `FP_∞`, which is type `FP_⊤`,
asks for a resolution by finitely generated free modules that is exact everywhere
(Bieri–Eckmann 1974, §3.3; Brown, *Cohomology of Groups*, VIII.5). -/
def IsOfTypeFPn (n : ℕ∞) : Prop :=
  Huber.IsPseudoCoherentOver (MonoidAlgebra R G) (Representation.trivial R G R).asModule n

/-- `G` is *of type `FP` over `R`*: the trivial module `R` has a resolution
`0 → P_m → ⋯ → P₀ → R → 0` of finite length by finitely generated projective `R[G]`-modules
(Brown, *Cohomology of Groups*, VIII.6). -/
def IsOfTypeFP : Prop :=
  ∃ m : ℕ, Module.IsFPD (MonoidAlgebra R G) (Representation.trivial R G R).asModule m

/-- `G` is *of type `FL` over `R`*: the trivial module `R` has a resolution
`0 → F_m → ⋯ → F₀ → R → 0` of finite length by finitely generated free `R[G]`-modules
(Brown, *Cohomology of Groups*, VIII.6). -/
def IsOfTypeFL : Prop :=
  Module.HasFiniteFreeResolution (MonoidAlgebra R G) (Representation.trivial R G R).asModule

/-- Type `FP_n` unfolded: the trivial module is `n`-pseudocoherent over the group ring. -/
theorem isOfTypeFPn_iff (n : ℕ∞) :
    IsOfTypeFPn R G n ↔
      Huber.IsPseudoCoherentOver (MonoidAlgebra R G) (Representation.trivial R G R).asModule n :=
  Iff.rfl

/-- Type `FP` unfolded: the trivial module is `m`-fpd over the group ring for some `m`. -/
theorem isOfTypeFP_iff :
    IsOfTypeFP R G ↔
      ∃ m : ℕ, Module.IsFPD (MonoidAlgebra R G) (Representation.trivial R G R).asModule m :=
  Iff.rfl

/-- Type `FL` unfolded: the trivial module has a finite free resolution over the group ring. -/
theorem isOfTypeFL_iff :
    IsOfTypeFL R G ↔
      Module.HasFiniteFreeResolution (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
  Iff.rfl

end Definitions

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞}

/-! ### Implications between the types -/

variable (R G) in
/-- **Every group is of type `FP_0`**: the trivial module is a cyclic `R[G]`-module. -/
@[simp]
theorem isOfTypeFPn_zero : IsOfTypeFPn R G 0 :=
  Huber.IsPseudoCoherentOver.zero_iff.mpr
    (Module.Finite.of_restrictScalars_finite R (MonoidAlgebra R G) _)

/-- A group of type `FP_n` is of type `FP_m` for every `m ≤ n`. -/
theorem IsOfTypeFPn.mono {m : ℕ∞} (h : IsOfTypeFPn R G n) (hm : m ≤ n) : IsOfTypeFPn R G m :=
  Huber.IsPseudoCoherentOver.mono h hm

/-- **Type `FP_∞` is type `FP_n` for every `n : ℕ`.** -/
theorem isOfTypeFPn_top_iff : IsOfTypeFPn R G ⊤ ↔ ∀ n : ℕ, IsOfTypeFPn R G n :=
  Huber.IsPseudoCoherentOver.top_iff

/-- A group of type `FP` is of type `FP_n` for every `n ∈ ℕ∞`, in particular of type `FP_∞`. -/
theorem IsOfTypeFP.isOfTypeFPn (h : IsOfTypeFP R G) (n : ℕ∞) : IsOfTypeFPn R G n :=
  have ⟨_, hm⟩ := h
  hm.isPseudoCoherentOver.mono le_top

/-- **A group of type `FL` is of type `FP`**: a finite free resolution is a finite projective
resolution. -/
theorem IsOfTypeFL.isOfTypeFP (h : IsOfTypeFL R G) : IsOfTypeFP R G :=
  have ⟨m, hm⟩ := (Module.hasFiniteFreeResolution_iff).mp h
  ⟨m, hm.isFPD⟩

/-- **Type `FP` is type `FP_∞` with finite projective dimension.** `G` is of type `FP` over `R`
exactly when it is of type `FP_∞` and the trivial module has finite projective dimension over
`R[G]` (Bieri–Eckmann 1974, Proposition 3.2). -/
theorem isOfTypeFP_iff_isOfTypeFPn_top_and_hasProjectiveDimensionLE :
    IsOfTypeFP R G ↔ IsOfTypeFPn R G ⊤ ∧
      ∃ m : ℕ, CategoryTheory.HasProjectiveDimensionLE
        (ModuleCat.of (MonoidAlgebra R G) (Representation.trivial R G R).asModule) m := by
  simp only [IsOfTypeFP, IsOfTypeFPn, Module.isFPD_iff_hasProjectiveDimensionLE]
  exact ⟨fun ⟨m, h, hm⟩ ↦ ⟨h, m, hm⟩, fun ⟨h, m, hm⟩ ↦ ⟨m, h, hm⟩⟩

/-! ### Invariance under isomorphisms of groups -/

section MulEquiv

variable {H : Type u} [Group H]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- An isomorphism of groups `G ≃* H` identifies the trivial modules over the group rings: the
identity of `R` is semilinear over the induced isomorphism `R[G] ≃+* R[H]`, since both group rings
act through their augmentations. -/
private noncomputable def trivialAsModuleSemilinearEquiv (e : G ≃* H) :
    (Representation.trivial R G R).asModule ≃ₛₗ[
      (MonoidAlgebra.mapDomainRingEquiv R e : MonoidAlgebra R G →+* MonoidAlgebra R H)]
      (Representation.trivial R H R).asModule :=
  { (Representation.trivial R G R).asModuleEquiv.toAddEquiv.trans
      (Representation.trivial R H R).asModuleEquiv.symm.toAddEquiv with
    map_smul' := fun x v ↦ by
      rw [Representation.trivial_asModule_smul, Representation.trivial_asModule_smul,
        RingHom.coe_coe, MonoidAlgebra.augmentation_mapDomainRingEquiv]
      exact ((Representation.trivial R G R).asModuleEquiv.trans
        (Representation.trivial R H R).asModuleEquiv.symm).map_smul _ v }

/-- **Type `FP_n` is invariant under isomorphisms of groups.** -/
theorem IsOfTypeFPn.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFPn R G n) : IsOfTypeFPn R H n :=
  Huber.IsPseudoCoherentOver.of_ringEquiv _ (trivialAsModuleSemilinearEquiv e) h

/-- **Type `FP` is invariant under isomorphisms of groups.** -/
theorem IsOfTypeFP.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFP R G) : IsOfTypeFP R H :=
  have ⟨m, hm⟩ := h
  ⟨m, hm.of_ringEquiv _ (trivialAsModuleSemilinearEquiv e)⟩

/-- **Type `FL` is invariant under isomorphisms of groups.** -/
theorem IsOfTypeFL.of_mulEquiv (e : G ≃* H) (h : IsOfTypeFL R G) : IsOfTypeFL R H :=
  have ⟨m, hm⟩ := (Module.hasFiniteFreeResolution_iff).mp h
  (Module.hasFiniteFreeResolution_iff).mpr
    ⟨m, hm.of_ringEquiv _ (trivialAsModuleSemilinearEquiv e)⟩

end MulEquiv

/-! ### Examples -/

section Examples

variable (R G)

/-- The augmentation `R[G] → R` as a map of `R[G]`-modules onto the trivial module,
`x ↦ x • 1`. -/
private noncomputable def augmentationToTrivial :
    MonoidAlgebra R G →ₗ[MonoidAlgebra R G] (Representation.trivial R G R).asModule :=
  toSpanSingleton _ _ ((Representation.trivial R G R).asModuleEquiv.symm 1)

private theorem augmentationToTrivial_apply (x : MonoidAlgebra R G) :
    (Representation.trivial R G R).asModuleEquiv (augmentationToTrivial R G x) =
      MonoidAlgebra.augmentation R G x := by
  rw [augmentationToTrivial, toSpanSingleton_apply, Representation.trivial_asModule_smul,
    map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

private theorem augmentationToTrivial_surjective :
    Function.Surjective (augmentationToTrivial R G) := fun v ↦
  ⟨MonoidAlgebra.single 1 ((Representation.trivial R G R).asModuleEquiv v),
    (Representation.trivial R G R).asModuleEquiv.injective (by
      rw [augmentationToTrivial_apply, MonoidAlgebra.augmentation_single])⟩

private theorem ker_augmentationToTrivial :
    ker (augmentationToTrivial R G) = RingHom.ker (MonoidAlgebra.augmentation R G) := by
  ext x
  rw [mem_ker, RingHom.mem_ker, ← (Representation.trivial R G R).asModuleEquiv.map_eq_zero_iff,
    augmentationToTrivial_apply]

/-- **The trivial group is of type `FL`**: the trivial module is the group ring itself. -/
theorem isOfTypeFL_of_subsingleton [Subsingleton G] : IsOfTypeFL R G := by
  have hker : ker (augmentationToTrivial R G) = ⊥ := by
    rw [ker_augmentationToTrivial,
      TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one R (g := 1)
        (Subsingleton.elim _ _), ← MonoidAlgebra.one_def, sub_self, Ideal.span_singleton_eq_bot]
  let e := LinearEquiv.ofBijective (augmentationToTrivial R G)
    ⟨ker_eq_bot.mp hker, augmentationToTrivial_surjective R G⟩
  exact (Module.hasFiniteFreeResolution_iff).mpr
    ⟨0, Module.hasFiniteFreeResolutionLE_zero.of_equiv e⟩

/-- **Over the zero ring every group is of type `FL`**: the trivial module is zero. -/
theorem isOfTypeFL_of_subsingleton_ring [Subsingleton R] : IsOfTypeFL R G :=
  have : Subsingleton (Representation.trivial R G R).asModule := inferInstanceAs (Subsingleton R)
  have : Module.Finite (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
    Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  (Module.hasFiniteFreeResolution_iff).mpr ⟨0, Module.hasFiniteFreeResolutionLE_zero⟩

variable {R G}

/-- **An infinite cyclic group is of type `FL`**, with the resolution
`0 → R[G] → R[G] → R → 0` whose first map is right multiplication by `g - 1` for a generator `g`
(Brown, *Cohomology of Groups*, I.4, Example 1). -/
theorem isOfTypeFL_of_forall_mem_zpowers {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hg' : ¬IsOfFinOrder g) : IsOfTypeFL R G := by
  -- Right multiplication by `g - 1` is injective, with range the augmentation ideal.
  let μ := toSpanSingleton (MonoidAlgebra R G) (MonoidAlgebra R G) (MonoidAlgebra.single g 1 - 1)
  have hμ : Function.Injective μ :=
    (TauCeti.isRegular_single_sub_one_of_not_isOfFinOrder (R := R) hg').right
  have hrange : range μ = ker (augmentationToTrivial R G) := by
    rw [ker_augmentationToTrivial, TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one R
      ((Subgroup.eq_top_iff' _).2 hg), range_toSpanSingleton]
  have hK : Module.HasFiniteFreeResolutionLE (MonoidAlgebra R G) 0
      (ker (augmentationToTrivial R G)) :=
    Module.hasFiniteFreeResolutionLE_zero.of_equiv
      ((LinearEquiv.ofInjective μ hμ).trans (.ofEq _ _ hrange))
  exact (Module.hasFiniteFreeResolution_iff).mpr
    ⟨1, .succ_of_surjective (augmentationToTrivial_surjective R G) hK⟩

/-- **The integers are of type `FL` over every ring**, generated by `1` of infinite order. -/
theorem isOfTypeFL_multiplicative_int (R : Type) [CommRing R] : IsOfTypeFL R (Multiplicative ℤ) :=
  isOfTypeFL_of_forall_mem_zpowers (g := Multiplicative.ofAdd 1)
    (fun x ↦ ⟨x.toAdd, by simp [← ofAdd_zsmul]⟩)
    (by simp [isOfFinOrder_iff_pow_eq_one, ← ofAdd_nsmul])

/-- **A finite group is of type `FP_∞` over a noetherian ring**, since its group ring is then
noetherian. -/
theorem isOfTypeFPn_top_of_finite [IsNoetherianRing R] [Finite G] : IsOfTypeFPn R G ⊤ :=
  have : IsNoetherianRing (MonoidAlgebra R G) := .of_finite R _
  have := Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  Huber.IsPseudoCoherentOver.of_isNoetherianRing

/-- **A finite group whose order is invertible in `R` is of type `FP` over `R`**: the trivial module
is a direct summand of `R[G]`, split by `r ↦ r • average`, where `average = |G|⁻¹ ∑_g g` is
`GroupAlgebra.average`. So it is finitely generated projective, with a resolution of length `0`. -/
theorem isOfTypeFP_of_invertible [Fintype G] [Invertible (Fintype.card G : R)] :
    IsOfTypeFP R G := by
  let e := (Representation.trivial R G R).asModuleEquiv
  -- `R[G]` acts on `average` through the augmentation, as it does on the trivial module.
  have hmul (x : MonoidAlgebra R G) : x * GroupAlgebra.average R G =
      MonoidAlgebra.augmentation R G x • GroupAlgebra.average R G := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | single g r => rw [← mul_one r, ← MonoidAlgebra.smul_single', smul_mul_assoc,
        GroupAlgebra.mul_average_left, MonoidAlgebra.augmentation_smul,
        MonoidAlgebra.augmentation_single, mul_one]
  have haug : MonoidAlgebra.augmentation R G (GroupAlgebra.average R G) = 1 := by
    simp [GroupAlgebra.average, MonoidAlgebra.of_apply]
  let s : (Representation.trivial R G R).asModule →ₗ[MonoidAlgebra R G] MonoidAlgebra R G :=
    { toFun := fun v ↦ e v • GroupAlgebra.average R G
      map_add' := fun v w ↦ by rw [map_add, add_smul]
      map_smul' := fun x v ↦ by
        rw [Representation.trivial_asModule_smul, map_smul, smul_eq_mul, RingHom.id_apply,
          smul_eq_mul, mul_smul_comm, hmul, smul_smul, mul_comm] }
  have hs : augmentationToTrivial R G ∘ₗ s = .id := by
    ext v
    refine e.injective ?_
    rw [comp_apply, augmentationToTrivial_apply, id_apply, coe_mk, AddHom.coe_mk,
      MonoidAlgebra.augmentation_smul, haug, mul_one]
  have : Module.Projective (MonoidAlgebra R G) (Representation.trivial R G R).asModule :=
    .of_split s (augmentationToTrivial R G) hs
  have := Huber.IsPseudoCoherentOver.zero_iff.mp (isOfTypeFPn_zero R G)
  exact ⟨0, .of_projective⟩

end Examples

end TauCeti
