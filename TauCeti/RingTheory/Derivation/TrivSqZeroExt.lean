/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Derivations and points of trivial square-zero extensions

An `R`-algebra homomorphism `A →ₐ[R] TrivSqZeroExt B M` into the trivial square-zero extension
of `B` by a `B`-bimodule `M`, lifting a fixed point `A →ₐ[R] B`, is the same data as an
`R`-derivation of `A` valued in `M`. This is the infinitesimal-lifting dictionary specialised to
the square-zero extension `TrivSqZeroExt.fstHom R B M`. For `M = B` it is the dual-number
dictionary (`DualNumber B = TrivSqZeroExt B B`), which identifies the tangent space of a functor
of points with a module of derivations: tangent vectors at a point are exactly the dual-number
points lying over it.

The fixed point is carried by the algebra-tower hypotheses `[Algebra A B]`
`[IsScalarTower R A B]`, as in `Mathlib.RingTheory.Derivation.ToSquareZero`. For an
arbitrary point `φ : A →ₐ[R] B`, instantiate the tower locally with
`letI := φ.toRingHom.toAlgebra` and `IsScalarTower.of_algHom φ` — in a fresh scope
only: installing the instance where an `SMul A B` already exists creates a diamond,
and derivations elaborated before it refer to the old point.

The `B`-bimodule `M` is an `A`-module through the point: `IsScalarTower A B M` and
`IsScalarTower A Bᵐᵒᵖ M` say that `a` acts on either side as `algebraMap A B a`. These are
exactly the compatibilities the Leibniz rule needs, and they hold for `M = B` by instance.

The construction is direct (send `d` to `a ↦ inl (algebraMap A B a) + inr (d a)`),
which keeps `B` an arbitrary semiring, where the ideal-general route through
`Mathlib.RingTheory.Derivation.ToSquareZero` would force a `CommRing`.

## Main declarations

* `Derivation.liftTrivSqZeroExt`: extend an `R`-derivation `A → M` along a compatible `R`-algebra
  map `A →ₐ[R] B` into `TrivSqZeroExt B M`.
* `TauCeti.derivationToTrivSqZeroExtEquivLift`: `R`-derivations `A → M` are equivalent to lifts
  `A →ₐ[R] TrivSqZeroExt B M` of the structure point along `TrivSqZeroExt.fstHom`.
* `TauCeti.tangentDualLift` and `TauCeti.tangentDualLiftEquiv`: lift an `o`-semilinear functional
  on the kernel of a `V`-algebra augmentation `x : S →ₐ[V] V` to a `V`-algebra tangent vector
  `S →ₐ[V] DualNumber k` over `o`, supported by `TauCeti.apply_algebraMap_eq_of_comp` and
  `TauCeti.apply_eq_zero_of_mem_ker_of_comp`.
-/

public section

namespace Derivation

open TrivSqZeroExt

/-- Extend an `R`-derivation `d : Derivation R A M` along a compatible `R`-algebra map
`ι : A →ₐ[R] B` into the trivial square-zero extension `TrivSqZeroExt B M`. This generalizes the
forward construction of `TauCeti.derivationToTrivSqZeroExtEquivLift` from an algebra tower to an
explicit structure map `ι` with compatible left and opposite scalar actions. -/
def liftTrivSqZeroExt {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) :
    A →ₐ[R] TrivSqZeroExt B M where
  toFun a := inl (ι a) + inr (d a)
  map_one' := by simp
  map_mul' a b := by ext <;> simp [hsmul, hop]
  map_zero' := by simp
  map_add' a b := by ext <;> simp
  commutes' r := by simp [algebraMap_eq_inl']

/-- Value of `Derivation.liftTrivSqZeroExt` on an element `a : A`. -/
lemma liftTrivSqZeroExt_apply {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    d.liftTrivSqZeroExt ι hsmul hop a = inl (ι a) + inr (d a) := by
  rfl

/-- First component of `Derivation.liftTrivSqZeroExt` agrees with the structure map `ι`. -/
@[simp]
lemma liftTrivSqZeroExt_fst {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    fst (d.liftTrivSqZeroExt ι hsmul hop a) = ι a := by
  rw [liftTrivSqZeroExt_apply]
  simp

/-- Second component of `Derivation.liftTrivSqZeroExt` agrees with the derivation `d`. -/
@[simp]
lemma liftTrivSqZeroExt_snd {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [AddCommMonoid M] [Algebra R A] [Algebra R B]
    [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
    [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]
    (d : Derivation R A M) (ι : A →ₐ[R] B)
    (hsmul : ∀ (a : A) (m : M), ι a • m = a • m)
    (hop : ∀ (a : A) (m : M), MulOpposite.op (ι a) • m = a • m) (a : A) :
    snd (d.liftTrivSqZeroExt ι hsmul hop a) = d a := by
  rw [liftTrivSqZeroExt_apply]
  simp

end Derivation

namespace TauCeti

open TrivSqZeroExt

section DerivationEquiv

variable (R A B : Type*) {M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
  [AddCommMonoid M] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Module B M] [Module Bᵐᵒᵖ M] [SMulCommClass B Bᵐᵒᵖ M]
  [Module R M] [IsScalarTower R B M] [IsScalarTower R Bᵐᵒᵖ M]

variable {A B} in
/-- The first component of a lift of the structure point is that point. -/
private lemma fst_apply_of_comp_eq {ψ : A →ₐ[R] TrivSqZeroExt B M}
    (hψ : (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B) (a : A) :
    fst (ψ a) = algebraMap A B a :=
  DFunLike.congr_fun hψ a

variable [Module A M] [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

variable {A B} in
/-- A derivation extends the structure point of the tower to a point of the trivial
square-zero extension: the value at `a` has first component `algebraMap A B a` and second
component `d a`. -/
private def liftOfDerivation (d : Derivation R A M) : A →ₐ[R] TrivSqZeroExt B M :=
  d.liftTrivSqZeroExt (IsScalarTower.toAlgHom R A B)
    (fun a m ↦ by simp [algebraMap_smul]) (fun a m ↦ by simp [← MulOpposite.algebraMap_apply])

/-- Lifting the structure point of an algebra to a trivial square-zero extension is the same
as giving a derivation: the equivalence between `R`-derivations `A → M` and points
`A →ₐ[R] TrivSqZeroExt B M` lying over the point `A →ₐ[R] B` of the tower. -/
def derivationToTrivSqZeroExtEquivLift :
    Derivation R A M ≃
      {ψ : A →ₐ[R] TrivSqZeroExt B M //
        (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B} where
  toFun d := ⟨liftOfDerivation R d, by ext a; simp [liftOfDerivation]⟩
  invFun ψ :=
    { toLinearMap := (sndHom B M).restrictScalars R ∘ₗ ψ.val.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' a b := by
        simp [fst_apply_of_comp_eq R ψ.property, ← MulOpposite.algebraMap_apply] }
  left_inv d := by ext a; simp [liftOfDerivation]
  right_inv ψ := by ext a <;> simp [liftOfDerivation, fst_apply_of_comp_eq R ψ.property]

variable {R A B}

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_apply_fst (d : Derivation R A M) (a : A) :
    fst ((derivationToTrivSqZeroExtEquivLift R A B d : A →ₐ[R] TrivSqZeroExt B M) a) =
      algebraMap A B a := by
  simp [derivationToTrivSqZeroExtEquivLift, liftOfDerivation]

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_apply_snd (d : Derivation R A M) (a : A) :
    snd ((derivationToTrivSqZeroExtEquivLift R A B d : A →ₐ[R] TrivSqZeroExt B M) a) =
      d a := by
  simp [derivationToTrivSqZeroExtEquivLift, liftOfDerivation]

@[simp]
lemma derivationToTrivSqZeroExtEquivLift_symm_apply (ψ : {ψ : A →ₐ[R] TrivSqZeroExt B M //
      (fstHom R B M).comp ψ = IsScalarTower.toAlgHom R A B}) (a : A) :
    (derivationToTrivSqZeroExtEquivLift R A B).symm ψ a = snd (ψ.val a) := by
  simp [derivationToTrivSqZeroExtEquivLift]

end DerivationEquiv

section AugmentationLift

variable {V S k : Type*} [CommSemiring V] [CommRing S] [Algebra V S] [CommSemiring k]
  [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}

/-- If `o : S →ₐ[V] k` factors through a `V`-algebra map `x : S →ₐ[V] V` as
`(Algebra.ofId V k).comp x = o`, then `o (algebraMap V S (x s)) = o s` for every `s : S`. -/
theorem apply_algebraMap_eq_of_comp (ho : (Algebra.ofId V k).comp x = o) (s : S) :
    o (algebraMap V S (x s)) = o s := by
  rw [AlgHom.commutes, ← ho, AlgHom.comp_apply, Algebra.ofId_apply]

/-- If `o : S →ₐ[V] k` factors through `x : S →ₐ[V] V` as `(Algebra.ofId V k).comp x = o`,
then `o` vanishes on `RingHom.ker x`. -/
theorem apply_eq_zero_of_mem_ker_of_comp (ho : (Algebra.ofId V k).comp x = o) {s : S}
    (hs : s ∈ RingHom.ker x) : o s = 0 := by
  rw [← apply_algebraMap_eq_of_comp ho s, RingHom.mem_ker.mp hs, map_zero, map_zero]

private noncomputable def tangentDerivation (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) :
    letI : Algebra S k := (o : S →+* k).toAlgebra
    Derivation V S k :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  letI : IsScalarTower V S k := .of_algebraMap_eq fun v ↦ by
    rw [RingHom.algebraMap_toAlgebra, RingHom.coe_coe, o.commutes]
  let f : S →ₗ[V] k :=
    { toFun s := l (x.augmentationProjection s)
      map_add' a b := by rw [map_add, map_add]
      map_smul' v a := by
        rw [RingHom.id_apply, map_smul, ← algebraMap_smul S v, l.map_smulₛₗ]
        simp [o.commutes, Algebra.smul_def] }
  have hf (s : S) : f s = l (x.augmentationProjection s) := rfl
  { toLinearMap := f
    map_one_eq_zero' := by
      rw [hf, AlgHom.augmentationProjection_one, map_zero]
    leibniz' a b := by
      have hker : o (x.augmentationProjection a : S) = 0 :=
        apply_eq_zero_of_mem_ker_of_comp ho (x.augmentationProjection a).property
      simp only [hf, x.augmentationProjection_mul, map_add, ← algebraMap_smul S (x a),
        ← algebraMap_smul S (x b), l.map_smulₛₗ, RingHom.coe_coe,
        apply_algebraMap_eq_of_comp ho, hker, smul_eq_mul, zero_mul, add_zero,
        RingHom.smul_toAlgebra] }

private lemma tangentDerivation_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) (s : S) :
    letI : Algebra S k := (o : S →+* k).toAlgebra
    tangentDerivation ho l s = l (x.augmentationProjection s) :=
  rfl

/-- Lift an `o`-semilinear functional `l` on the kernel of a `V`-algebra augmentation
`x : S →ₐ[V] V` to a `V`-algebra tangent vector `S →ₐ[V] DualNumber k` lying over `o`. -/
noncomputable def tangentDualLift (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) :
    S →ₐ[V] DualNumber k :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  (tangentDerivation ho l).liftTrivSqZeroExt o
    (fun s y ↦ by simp [RingHom.smul_toAlgebra])
    (fun s y ↦ by
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact mul_comm _ _)

/-- The scalar component of `TauCeti.tangentDualLift` is `o`. -/
@[simp]
theorem tangentDualLift_fst (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) (s : S) :
    (tangentDualLift ho l s).fst = o s :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  Derivation.liftTrivSqZeroExt_fst (tangentDerivation ho l) o _ _ s

/-- The infinitesimal component of `TauCeti.tangentDualLift` at `s : S` evaluates `l` on the
augmentation projection `x.augmentationProjection s`. -/
@[simp]
theorem tangentDualLift_snd (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) (s : S) :
    (tangentDualLift ho l s).snd = l (x.augmentationProjection s) :=
  letI : Algebra S k := (o : S →+* k).toAlgebra
  (Derivation.liftTrivSqZeroExt_snd (tangentDerivation ho l) o _ _ s).trans
    (tangentDerivation_apply ho l s)

/-- Value of `TauCeti.tangentDualLift` on an element `s : S`. -/
theorem tangentDualLift_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) (s : S) :
    tangentDualLift ho l s =
      TrivSqZeroExt.inl (o s) + TrivSqZeroExt.inr (l (x.augmentationProjection s)) := by
  ext
  · simp
  · simp

/-- On `RingHom.ker x`, the infinitesimal component of `TauCeti.tangentDualLift` is `l`. -/
theorem tangentDualLift_snd_of_mem_ker (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) {s : S} (hs : s ∈ RingHom.ker x) :
    (tangentDualLift ho l s).snd = l ⟨s, hs⟩ := by
  simp [x.augmentationProjection_of_mem_ker hs]

/-- Lifting the zero functional gives the scalar embedding `TrivSqZeroExt.inlAlgHom` composed
with `o`. -/
@[simp]
theorem tangentDualLift_zero (ho : (Algebra.ofId V k).comp x = o) :
    tangentDualLift ho (0 : RingHom.ker x →ₛₗ[(o : S →+* k)] k) =
      (TrivSqZeroExt.inlAlgHom V k k).comp o := by
  ext s
  · simp
  · simp

/-- Recover the `o`-semilinear functional on `RingHom.ker x` from a tangent vector over `o`. -/
private noncomputable def tangentDualLiftInv (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) :
    RingHom.ker x →ₛₗ[(o : S →+* k)] k where
  toFun s := (w.val (s : S)).snd
  map_add' a b := by simp
  map_smul' r a := by
    have ha_fst : (w.val (a : S)).fst = 0 :=
      (w.property a).trans (apply_eq_zero_of_mem_ker_of_comp ho a.property)
    have hmul := congrArg TrivSqZeroExt.snd (w.val.map_mul r (a : S))
    simp [w.property r, ha_fst] at hmul ⊢

private lemma tangentDualLiftInv_apply (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) (s : RingHom.ker x) :
    tangentDualLiftInv ho w s = (w.val (s : S)).snd :=
  rfl

/-- Equivalence between `o`-semilinear functionals on `RingHom.ker x` and `V`-algebra tangent
vectors `S →ₐ[V] DualNumber k` lying over `o`. -/
noncomputable def tangentDualLiftEquiv (ho : (Algebra.ofId V k).comp x = o) :
    (RingHom.ker x →ₛₗ[(o : S →+* k)] k) ≃
      {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s} where
  toFun l := ⟨tangentDualLift ho l, tangentDualLift_fst ho l⟩
  invFun := tangentDualLiftInv ho
  left_inv l := by
    ext s
    exact tangentDualLift_snd_of_mem_ker ho l s.property
  right_inv w := by
    ext s
    · rw [tangentDualLift_fst, w.property s]
    · have hx : (w.val (algebraMap V S (x s))).snd = 0 := by
        rw [w.val.commutes, TrivSqZeroExt.algebraMap_eq_inl']
        simp
      have hs : s = algebraMap V S (x s) + (s - algebraMap V S (x s)) :=
        (add_sub_cancel _ _).symm
      have hadd := congrArg TrivSqZeroExt.snd (congrArg w.val hs)
      simp only [map_add, TrivSqZeroExt.snd_add, hx, zero_add] at hadd
      rw [tangentDualLift_snd, tangentDualLiftInv_apply, x.coe_augmentationProjection]
      exact hadd.symm

/-- Forward application of `TauCeti.tangentDualLiftEquiv`. -/
@[simp]
theorem tangentDualLiftEquiv_apply (ho : (Algebra.ofId V k).comp x = o)
    (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k) :
    (tangentDualLiftEquiv ho l : S →ₐ[V] DualNumber k) = tangentDualLift ho l := by
  simp [tangentDualLiftEquiv]

/-- Inverse application of `TauCeti.tangentDualLiftEquiv`: on `RingHom.ker x`, the recovered
functional evaluates a tangent vector via `s ↦ (w s).snd`. -/
@[simp]
theorem tangentDualLiftEquiv_symm_apply (ho : (Algebra.ofId V k).comp x = o)
    (w : {w : S →ₐ[V] DualNumber k // ∀ s : S, (w s).fst = o s}) (s : RingHom.ker x) :
    (tangentDualLiftEquiv ho).symm w s = (w.val (s : S)).snd := by
  rw [tangentDualLiftEquiv, Equiv.coe_fn_symm_mk, tangentDualLiftInv_apply]

/-- `TauCeti.tangentDualLift` is injective on `o`-semilinear functionals on `RingHom.ker x`. -/
theorem tangentDualLift_injective (ho : (Algebra.ofId V k).comp x = o) :
    Function.Injective (tangentDualLift ho) :=
  fun _ _ h ↦ (tangentDualLiftEquiv ho).injective (Subtype.ext h)

/-- Two `o`-semilinear functionals on `RingHom.ker x` yield the same tangent vector if and only if
they are equal. -/
@[simp]
theorem tangentDualLift_inj (ho : (Algebra.ofId V k).comp x = o)
    {l₁ l₂ : RingHom.ker x →ₛₗ[(o : S →+* k)] k} :
    tangentDualLift ho l₁ = tangentDualLift ho l₂ ↔ l₁ = l₂ :=
  (tangentDualLift_injective ho).eq_iff

/-- When `I ≤ RingHom.ker x` and `l` vanishes on `I`, `TauCeti.tangentDualLift ho l` kills `I`. -/
theorem le_ker_tangentDualLift (ho : (Algebra.ofId V k).comp x = o) {I : Ideal S}
    (hI : I ≤ RingHom.ker x) (l : RingHom.ker x →ₛₗ[(o : S →+* k)] k)
    (hl : ∀ s (hs : s ∈ I), l ⟨s, hI hs⟩ = 0) :
    I ≤ RingHom.ker (tangentDualLift ho l) := by
  intro s hs
  have hos : o s = 0 := apply_eq_zero_of_mem_ker_of_comp ho (hI hs)
  rw [RingHom.mem_ker]
  ext
  · simp [hos]
  · rw [tangentDualLift_snd_of_mem_ker ho l (hI hs), hl s hs, TrivSqZeroExt.snd_zero]

end AugmentationLift

end TauCeti
