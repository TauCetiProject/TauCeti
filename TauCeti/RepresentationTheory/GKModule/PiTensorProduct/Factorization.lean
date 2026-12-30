/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.Tensor.Pi.Factorization

/-!
# Factorization of irreducible modules for a product of Harish-Chandra pairs

Let `p` identify a pair `(L, K)` with a finite product of pairs `(𝔤 i, G i)`, over an algebraically
closed field. An irreducible admissible `(L, K)`-module on which `K` acts semisimply is a tensor
product of irreducible admissible `(𝔤 i, G i)`-modules
(`TauCeti.GKModule.ProductHom.exists_tensor_hom_bijective`). For the archimedean component of an
automorphic representation, the factors are its components at the infinite places. If `K` is a
compact Lie group and the module is compatible with its Lie algebra, then `K` acts semisimply
(`TauCeti.GKModule.IsCompatible.isSemisimpleRepresentation`).

The operators through which `𝔤 i` and `G i` act on a module `M` generate a monoid. These monoids
commute with each other, their product acts irreducibly on `M`, and the theorem is
`Representation.IsIrreducible.exists_piCyclicFactorsMap_bijective` for this action.

## Main definitions

* `TauCeti.GKModule.ProductHom.compactSingle`, `TauCeti.GKModule.ProductHom.lieSingle`: the
  inclusions of the factor at `i`, when `p` is bijective.
* `TauCeti.GKModule.ProductHom.factor`: the restriction of a module to the factor at `i`.

## Main statements

* `TauCeti.GKModule.ProductHom.exists_tensor_hom_bijective`: the factorization.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §3.
-/

public section

noncomputable section

open scoped TensorProduct
open Representation

namespace TauCeti.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ProductHom

variable {ι : Type*} [DecidableEq ι] {k K L : Type*} [Field k] [Monoid K] [LieRing L]
  [LieAlgebra k L] {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)]
  [∀ i, LieAlgebra k (𝔤 i)] {Ad : Representation k K L}
  {α : ∀ i, Representation k (G i) (𝔤 i)} (p : ProductHom Ad α)

/-- The inclusion of the compact group of the factor at `i`, if `p` is an isomorphism on compact
groups. -/
def compactSingle (hc : Function.Bijective p.compact) (i : ι) : G i →* K :=
  (MulEquiv.ofBijective p.compact hc).symm.toMonoidHom.comp (MonoidHom.mulSingle G i)

@[simp]
theorem compact_compactSingle (hc : Function.Bijective p.compact) (i : ι) (g : G i) :
    p.compact (p.compactSingle hc i g) = Pi.mulSingle i g :=
  (MulEquiv.ofBijective p.compact hc).apply_symm_apply _

/-- The inclusion of the Lie algebra of the factor at `i`, if `p` is an isomorphism on Lie
algebras. -/
def lieSingle (hl : Function.Bijective p.lie) (i : ι) : 𝔤 i →ₗ⁅k⁆ L :=
  (LieEquiv.ofBijective p.lie hl).symm.toLieHom.comp (LieHom.single k 𝔤 i)

@[simp]
theorem lie_lieSingle (hl : Function.Bijective p.lie) (i : ι) (X : 𝔤 i) :
    p.lie (p.lieSingle hl i X) = Pi.single i X :=
  ((LieEquiv.ofBijective p.lie hl).apply_symm_apply _).trans (LieHom.single_apply i X)

variable {p} (hc : Function.Bijective p.compact) (hl : Function.Bijective p.lie)

/-- The inclusions of the factor at `i` form a morphism of pairs. -/
theorem lieSingle_ad (i : ι) (g : G i) (X : 𝔤 i) :
    p.lieSingle hl i (α i g X) = Ad (p.compactSingle hc i g) (p.lieSingle hl i X) := by
  refine hl.1 (funext fun j ↦ ?_)
  rw [p.map_ad, lie_lieSingle, lie_lieSingle, compact_compactSingle]
  obtain rfl | hij := eq_or_ne j i
  · simp
  · simp [hij]

/-- The compact group of one factor acts trivially on the Lie algebra of another. -/
theorem ad_compactSingle_lieSingle_of_ne {i j : ι} (hij : i ≠ j) (g : G i) (X : 𝔤 j) :
    Ad (p.compactSingle hc i g) (p.lieSingle hl j X) = p.lieSingle hl j X := by
  refine hl.1 (funext fun l ↦ ?_)
  rw [p.map_ad, lie_lieSingle, compact_compactSingle]
  obtain rfl | hlj := eq_or_ne l j
  · simp [hij.symm]
  · simp [hlj]

/-- The Lie algebras of distinct factors commute. -/
theorem lie_lieSingle_lieSingle_of_ne {i j : ι} (hij : i ≠ j) (X : 𝔤 i) (Y : 𝔤 j) :
    ⁅p.lieSingle hl i X, p.lieSingle hl j Y⁆ = 0 := by
  refine hl.1 (funext fun l ↦ ?_)
  rw [LieHom.map_lie, lie_lieSingle, lie_lieSingle, map_zero, LieAlgebra.Pi.bracket_apply]
  obtain rfl | hli := eq_or_ne l i
  · simp [hij]
  · simp [hli]

/-- The compact groups of distinct factors commute. -/
theorem commute_compactSingle_of_ne {i j : ι} (hij : i ≠ j) (g : G i) (h : G j) :
    Commute (p.compactSingle hc i g) (p.compactSingle hc j h) :=
  hc.1 <| by simpa using (Pi.mulSingle_commute hij g h).eq

/-- An element of the Lie algebra is the sum of its components. -/
theorem sum_lieSingle_lie [Fintype ι] (X : L) : ∑ i, p.lieSingle hl i (p.lie X i) = X :=
  hl.1 <| by simp [map_sum, Finset.univ_sum_single]

variable {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]

variable (p V) in
/-- The action of the Lie algebra of the factor at `i` on a module for `L`. -/
abbrev factorLieRingModule (i : ι) : LieRingModule (𝔤 i) V :=
  LieRingModule.compLieHom V (p.lieSingle hl i)

variable (p V) in
/-- The action of the Lie algebra of the factor at `i` is linear over the coefficient field. -/
theorem factorLieModule (i : ι) :
    letI := p.factorLieRingModule hl V i
    LieModule k (𝔤 i) V :=
  LieModule.compLieHom V (p.lieSingle hl i)

variable [Ad.IsLieAction]

section Operators

variable (M : GKModule Ad V)

/-- The monoid of operators on `M` generated by the factor at `i`. -/
private def operators (i : ι) : Submonoid (Module.End k V) :=
  Submonoid.closure (Set.range (fun g ↦ M.ρ (p.compactSingle hc i g)) ∪
    Set.range fun X ↦ LieModule.toEnd k L V (p.lieSingle hl i X))

/-- The action of the compact group of the factor at `i` by operators. -/
private def compactOp (i : ι) : G i →* operators hc hl M i :=
  (M.ρ.comp (p.compactSingle hc i)).codRestrict _ fun g ↦
    Submonoid.subset_closure (Or.inl ⟨g, rfl⟩)

/-- The action of the Lie algebra of the factor at `i` by operators. -/
private def lieOp (i : ι) (X : 𝔤 i) : operators hc hl M i :=
  ⟨LieModule.toEnd k L V (p.lieSingle hl i X), Submonoid.subset_closure (Or.inr ⟨X, rfl⟩)⟩

private theorem commute_operators {i j : ι} (hij : i ≠ j) (a : operators hc hl M i)
    (b : operators hc hl M j) : Commute (a : Module.End k V) b := by
  have hmix {i j : ι} (hij : i ≠ j) (g : G i) (X : 𝔤 j) : Commute (M.ρ (p.compactSingle hc i g))
      (LieModule.toEnd k L V (p.lieSingle hl j X)) := LinearMap.ext fun v ↦ by
    simpa [mul_apply_eq_comp, ad_compactSingle_lieSingle_of_ne hc hl hij] using
      M.map_lie (p.compactSingle hc i g) (p.lieSingle hl j X) v
  have hgen : ∀ x ∈ Set.range (fun g ↦ M.ρ (p.compactSingle hc i g)) ∪
      Set.range (fun X ↦ LieModule.toEnd k L V (p.lieSingle hl i X)),
      ∀ y ∈ Set.range (fun g ↦ M.ρ (p.compactSingle hc j g)) ∪
        Set.range (fun X ↦ LieModule.toEnd k L V (p.lieSingle hl j X)), Commute x y := by
    rintro _ (⟨g, rfl⟩ | ⟨X, rfl⟩) _ (⟨h, rfl⟩ | ⟨Y, rfl⟩)
    · exact (commute_compactSingle_of_ne hc hij g h).map M.ρ
    · exact hmix hij g Y
    · exact (hmix hij.symm h X).symm
    · refine LinearMap.ext fun v ↦ ?_
      have h := lie_lie (p.lieSingle hl i X) (p.lieSingle hl j Y) v
      rw [lie_lieSingle_lieSingle_of_ne hl hij, zero_lie] at h
      simpa [mul_apply_eq_comp] using (sub_eq_zero.1 h.symm)
  refine Submonoid.closure_induction (motive := fun x _ ↦ Commute x (b : Module.End k V))
    (fun x hx ↦ ?_) (Commute.one_left _) (fun _ _ _ _ hx hy ↦ hx.mul_left hy) a.property
  exact Submonoid.closure_induction (motive := fun y _ ↦ Commute x y) (fun y hy ↦ hgen x hx y hy)
    (Commute.one_right _) (fun _ _ _ _ hx hy ↦ hx.mul_right hy) b.property

variable [Fintype ι]

/-- The product of the monoids of operators of the factors acts on `M`. -/
private def operatorRep : Representation k (∀ i, operators hc hl M i) V :=
  MonoidHom.noncommPiCoprod (fun i ↦ (operators hc hl M i).subtype)
    fun _ _ hij ↦ commute_operators hc hl M hij

private theorem operatorRep_mulSingle (i : ι) (a : operators hc hl M i) :
    operatorRep hc hl M (Pi.mulSingle i a) = a :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

private theorem ρ_eq_operatorRep (g : K) :
    M.ρ g = operatorRep hc hl M (MonoidHom.piMap (compactOp hc hl M) (p.compact g)) := by
  let e := MulEquiv.ofBijective p.compact hc
  have h : M.ρ.comp e.symm.toMonoidHom =
      (operatorRep hc hl M).comp (MonoidHom.piMap (compactOp hc hl M)) := by
    refine MonoidHom.ext fun x ↦ ?_
    rw [apply_eq_noncommProd (τ := M.ρ.comp e.symm.toMonoidHom), apply_eq_noncommProd
      (τ := (operatorRep hc hl M).comp (MonoidHom.piMap (compactOp hc hl M)))]
    refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
    have hi : MonoidHom.piMap (compactOp hc hl M) (Pi.mulSingle i (x i)) =
        Pi.mulSingle i (compactOp hc hl M i (x i)) := funext fun j ↦
      Pi.apply_mulSingle (fun j ↦ compactOp hc hl M j) (fun j ↦ map_one _) i (x i) j
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hi, operatorRep_mulSingle]
    -- `compactOp` is by definition the restriction of `M.ρ` to the factor.
    rfl
  have h' := DFunLike.congr_fun h (p.compact g)
  rwa [MonoidHom.comp_apply, show e.symm.toMonoidHom (p.compact g) = g from
    e.symm_apply_apply g] at h'

private theorem lie_eq_sum_operatorRep (X : L) (v : V) :
    ⁅X, v⁆ = ∑ i, operatorRep hc hl M (Pi.mulSingle i (lieOp hc hl M i (p.lie X i))) v := by
  conv_lhs => rw [← sum_lieSingle_lie hl X, sum_lie]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [operatorRep_mulSingle]; rfl

private theorem isIrreducible_operatorRep {M : GKModule Ad V} (hM : M.IsIrreducible) :
    (operatorRep hc hl M).IsIrreducible := by
  have := hM.nontrivial
  refine IsSimpleOrder.of_forall_eq_top fun S hS ↦ ?_
  let N : GKSubmodule M :=
    { toLieSubmodule :=
        { S.toSubmodule with
          lie_mem := fun {X v} hv ↦ by
            rw [lie_eq_sum_operatorRep hc hl M]
            exact S.toSubmodule.sum_mem fun i _ ↦ S.apply_mem_toSubmodule _ hv }
      apply_mem := fun g v hv ↦ by
        rw [ρ_eq_operatorRep hc hl M]
        exact S.apply_mem_toSubmodule _ hv }
  have hN (v : V) : v ∈ N ↔ v ∈ S := Iff.rfl
  obtain h | h := hM.eq_bot_or_eq_top N
  · exact absurd (SetLike.ext fun v ↦ by simp [← hN, h]) hS
  · exact SetLike.ext fun v ↦ by simp [← hN, h]

end Operators

variable (p) [∀ i, (α i).IsLieAction] (M : GKModule Ad V)

/-- **Restriction to one factor**: the module `M` with the actions of the compact group and of the
Lie algebra of the factor at `i`, if `p` identifies the pair with a product of pairs. -/
def factor (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    GKModule (α i) V :=
  letI := p.factorLieRingModule hl V i
  letI := p.factorLieModule hl V i
  { ρ := M.ρ.comp (p.compactSingle hc i)
    map_lie := fun g X v ↦ by
      rw [LieRingModule.compLieHom_apply, LieRingModule.compLieHom_apply, lieSingle_ad hc]
      exact M.map_lie (p.compactSingle hc i g) (p.lieSingle hl i X) v
    isGFinite := fun v ↦ (M.isGFinite v).comp (p.compactSingle hc i) }

/-- The compact group of the factor at `i` acts through its inclusion. -/
@[simp]
theorem factor_ρ (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    (p.factor hc hl M i).ρ = M.ρ.comp (p.compactSingle hc i) :=
  (rfl)

variable {p} [Fintype ι]

section FactorSubmodule

/-- A subspace stable under the operators of the factor at `i`, as a submodule of the restriction of
`M` to that factor. -/
private def factorSubmodule (i : ι)
    (S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    GKSubmodule (p.factor hc hl M i) :=
  letI := p.factorLieRingModule hl V i
  letI := p.factorLieModule hl V i
  { toLieSubmodule :=
      { S.toSubmodule with
        lie_mem := fun {X v} hv ↦ by
          have h := S.apply_mem_toSubmodule (lieOp hc hl M i X) hv
          rwa [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, operatorRep_mulSingle] at h }
    apply_mem := fun g v hv ↦ by
      have h := S.apply_mem_toSubmodule (compactOp hc hl M i g) hv
      rwa [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, operatorRep_mulSingle] at h }

/-- The identity map from `factorSubmodule` to the subspace it is built from. -/
private def factorSubmoduleEquiv (i : ι)
    (S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    (factorSubmodule hc hl M i S).toLieSubmodule ≃ₗ[k] S.toSubmodule where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {hc hl M}

private theorem factorSubmoduleEquiv_apply_coe {i : ι}
    {S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))} :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    ∀ x : (factorSubmodule hc hl M i S).toLieSubmodule,
      (factorSubmoduleEquiv hc hl M i S x : V) = x :=
  fun _ ↦ rfl

private theorem factorSubmoduleEquiv_ρ {i : ι}
    {S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))} (g : G i) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    ∀ x : (factorSubmodule hc hl M i S).toLieSubmodule,
      factorSubmoduleEquiv hc hl M i S
        (((p.factor hc hl M i).submodule (factorSubmodule hc hl M i S)).ρ g x) =
      S.toRepresentation (compactOp hc hl M i g) (factorSubmoduleEquiv hc hl M i S x) := by
  let := p.factorLieRingModule hl V i
  let := p.factorLieModule hl V i
  intro x
  refine Subtype.ext ?_
  rw [Subrepresentation.coe_toRepresentation_apply, MonoidHom.comp_apply, MonoidHom.mulSingle_apply,
    operatorRep_mulSingle, factorSubmoduleEquiv_apply_coe, submodule_ρ_apply_coe, factor_ρ]
  -- `compactOp` is by definition the restriction of `M.ρ` to the factor.
  rfl

private theorem factorSubmoduleEquiv_lie {i : ι}
    {S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))} (X : 𝔤 i) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    ∀ x : (factorSubmodule hc hl M i S).toLieSubmodule,
      factorSubmoduleEquiv hc hl M i S ⁅X, x⁆ =
      S.toRepresentation (lieOp hc hl M i X) (factorSubmoduleEquiv hc hl M i S x) := by
  let := p.factorLieRingModule hl V i
  let := p.factorLieModule hl V i
  intro x
  refine Subtype.ext ?_
  rw [Subrepresentation.coe_toRepresentation_apply, MonoidHom.comp_apply, MonoidHom.mulSingle_apply,
    operatorRep_mulSingle]
  -- Both sides are by definition the bracket with `p.lieSingle hl i X`.
  rfl

private theorem isIrreducible_factorSubmodule {i : ι}
    {S : Subrepresentation ((operatorRep hc hl M).comp (MonoidHom.mulSingle _ i))}
    (hS : S.toRepresentation.IsIrreducible) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    ((p.factor hc hl M i).submodule (factorSubmodule hc hl M i S)).IsIrreducible := by
  let := p.factorLieRingModule hl V i
  let := p.factorLieModule hl V i
  have := hS.nontrivial
  have := (factorSubmoduleEquiv hc hl M i S).toEquiv.nontrivial
  refine IsIrreducible.mk fun N hN ↦ ?_
  let e := factorSubmoduleEquiv hc hl M i S
  let T : Subrepresentation S.toRepresentation :=
    { toSubmodule := N.toLieSubmodule.toSubmodule.comap e.symm.toLinearMap
      apply_mem_toSubmodule := fun a ↦ by
        obtain ⟨a, ha⟩ := a
        induction ha using Submonoid.closure_induction with
        | mem a ha =>
          obtain ⟨g, rfl⟩ | ⟨X, rfl⟩ := ha
          · intro x hx
            have h := factorSubmoduleEquiv_ρ (S := S) g (e.symm x)
            rw [e.apply_symm_apply] at h
            exact (e.symm_apply_eq.2 h.symm) ▸ N.apply_mem g hx
          · intro x hx
            have h := factorSubmoduleEquiv_lie (S := S) X (e.symm x)
            rw [e.apply_symm_apply] at h
            exact (e.symm_apply_eq.2 h.symm) ▸ N.toLieSubmodule.lie_mem hx
        | one => exact fun x hx ↦ by rwa [← Submonoid.one_def, map_one, one_apply_eq_self]
        | mul a b ha hb iha ihb =>
          intro x hx
          have h := iha (ihb hx)
          rwa [← mul_apply_eq_comp, ← map_mul] at h }
  have hT (x) : x ∈ T ↔ e.symm x ∈ N := Iff.rfl
  obtain h | h := hS.eq_bot_or_eq_top T
  · refine absurd (SetLike.ext fun x ↦ ?_) hN
    rw [← e.symm_apply_apply x, ← hT, h]
    simp
  · refine SetLike.ext fun x ↦ ?_
    rw [← e.symm_apply_apply x, ← hT, h]
    simp

/-- The external tensor product of the cyclic factors of a vector, with values in `M`. -/
private def tensorHomOfVector (hc : Function.Bijective p.compact) (hl : Function.Bijective p.lie)
    (M : GKModule Ad V) (u : V) :
    letI (i : ι) := p.factorLieRingModule hl V i
    letI (i : ι) := p.factorLieModule hl V i
    letI P (i : ι) := factorSubmodule hc hl M i (piCyclicFactor (operatorRep hc hl M) u i)
    letI := p.lieRingModule fun i ↦ (P i).toLieSubmodule
    letI := p.lieModule fun i ↦ (P i).toLieSubmodule
    (p.tensor fun i ↦ (p.factor hc hl M i).submodule (P i)).Hom M := by
  letI (i : ι) := p.factorLieRingModule hl V i
  letI (i : ι) := p.factorLieModule hl V i
  letI S (i : ι) := piCyclicFactor (operatorRep hc hl M) u i
  letI P (i : ι) := factorSubmodule hc hl M i (S i)
  letI := p.lieRingModule fun i ↦ (P i).toLieSubmodule
  letI := p.lieModule fun i ↦ (P i).toLieSubmodule
  letI e (i : ι) := factorSubmoduleEquiv hc hl M i (S i)
  letI f := piCyclicFactorsMap (operatorRep hc hl M) u
  letI F := f.toLinearMap ∘ₗ (PiTensorProduct.congr e).toLinearMap
  have hF (x) : F (PiTensorProduct.tprod k x) = f (PiTensorProduct.tprod k fun i ↦ e i (x i)) := by
    simp [F]
  refine ⟨⟨F, fun {X x} ↦ ?_⟩, fun g x ↦ ?_⟩
  · refine LinearMap.congr_fun (f := F ∘ₗ LieModule.toEnd k L _ X)
      (g := LieModule.toEnd k L V X ∘ₗ F) (PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ ?_) x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LieModule.toEnd_apply_apply]
    rw [p.lie_tprod, map_sum, hF, lie_eq_sum_operatorRep hc hl M]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hF, ← f.isIntertwining, piExternalTensor_apply_tprod]
    refine congrArg f (congrArg _ (funext fun j ↦ ?_))
    obtain rfl | hj := eq_or_ne j i
    · rw [Function.update_self, Pi.mulSingle_eq_same]
      exact factorSubmoduleEquiv_lie _ _
    · rw [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one, one_apply_eq_self]
  · refine LinearMap.congr_fun (f := F ∘ₗ (p.tensor _).ρ g) (g := M.ρ g ∘ₗ F)
      (PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ ?_) x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [tensor_ρ_apply_tprod, hF, hF, ρ_eq_operatorRep hc hl M, ← f.isIntertwining,
      piExternalTensor_apply_tprod]
    exact congrArg f (congrArg _ (funext fun i ↦ factorSubmoduleEquiv_ρ _ _))

end FactorSubmodule

/-- **Flath's theorem at the infinite places.** Let `p` identify the pair `(L, K)` with a finite
product of pairs `(𝔤 i, G i)`, and let `M` be an irreducible admissible `(L, K)`-module over an
algebraically closed field on which `K` acts semisimply. Then `M` is the tensor product of
irreducible admissible `(𝔤 i, G i)`-modules, which can be chosen as submodules of the restrictions
of `M` to the factors. -/
theorem exists_tensor_hom_bijective [IsAlgClosed k] {M : GKModule Ad V} (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) [M.ρ.IsSemisimpleRepresentation] :
    letI (i : ι) := p.factorLieRingModule hl V i
    letI (i : ι) := p.factorLieModule hl V i
    ∃ P : ∀ i, GKSubmodule (p.factor hc hl M i),
      (∀ i, ((p.factor hc hl M i).submodule (P i)).IsIrreducible ∧
        ((p.factor hc hl M i).submodule (P i)).ρ.HasFiniteMultiplicities) ∧
      letI := p.lieRingModule fun i ↦ (P i).toLieSubmodule
      letI := p.lieModule fun i ↦ (P i).toLieSubmodule
      ∃ f : (p.tensor fun i ↦ (p.factor hc hl M i).submodule (P i)).Hom M,
        Function.Bijective f := by
  let (i : ι) := p.factorLieRingModule hl V i
  let (i : ι) := p.factorLieModule hl V i
  let q := (MulEquiv.ofBijective p.compact hc).symm.toMonoidHom
  have hq : (operatorRep hc hl M).comp (MonoidHom.piMap (compactOp hc hl M)) = M.ρ.comp q :=
    MonoidHom.ext fun g ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ρ_eq_operatorRep hc hl M]
      exact congrArg _ (congrArg _ ((MulEquiv.ofBijective p.compact hc).apply_symm_apply g).symm)
  have hqs : Function.Surjective q := (MulEquiv.ofBijective p.compact hc).symm.surjective
  have : IsSemisimpleRepresentation
      ((operatorRep hc hl M).comp (MonoidHom.piMap (compactOp hc hl M))) :=
    hq ▸ (q.isSemisimpleRepresentation_comp_surjective_iff hqs M.ρ).2 ‹_›
  obtain ⟨u, -, hu, hbij⟩ :=
    (isIrreducible_operatorRep hc hl hM).exists_piCyclicFactorsMap_bijective (compactOp hc hl M)
      (fun v ↦ hq ▸ (M.isGFinite v).comp q) (hq ▸ hadm.comp_of_surjective hqs)
  refine ⟨fun i ↦ factorSubmodule hc hl M i (piCyclicFactor (operatorRep hc hl M) u i), fun i ↦
    ⟨isIrreducible_factorSubmodule (hu i).1, ?_⟩, tensorHomOfVector hc hl M u, ?_⟩
  · exact (hu i).2.of_injective
      ((factorSubmoduleEquiv hc hl M i _).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
        factorSubmoduleEquiv_ρ) (factorSubmoduleEquiv hc hl M i _).injective
  · -- `tensorHomOfVector` is by definition this composite.
    exact hbij.comp (PiTensorProduct.congr _).bijective

end ProductHom
end TauCeti.GKModule
