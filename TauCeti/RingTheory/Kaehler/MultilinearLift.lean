/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Lift
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Multilinear and symmetric maps on Kähler differentials from multiderivations

Let `A` be a commutative `R`-algebra and `N` an `A`-module. An `R`-multilinear map `f : Aⁿ → N`
that is a derivation in each argument extends uniquely to an `A`-multilinear map on `n`-tuples of
Kähler differentials with `(da₁, …, daₙ) ↦ f (a₁, …, aₙ)`. If `f` is moreover symmetric, so is the
extension, and it descends to an `A`-linear map on the symmetric power `Symⁿ_A Ω[A⁄R]`. For `n = 1`
this is the universal property of `Ω[A⁄R]`.

The alternating counterpart, for exterior powers, is in
`TauCeti.RingTheory.Kaehler.AlternatingLift`.

## Main definitions

* `MultilinearMap.liftKaehlerDifferential`: the `A`-multilinear map on `Ω[A⁄R]` induced by a
  multiderivation.
* `MultilinearMap.liftSymmetricPowerKaehlerDifferential`: the `A`-linear map on `Symⁿ_A Ω[A⁄R]`
  induced by a symmetric multiderivation.

## Main results

* `KaehlerDifferential.multilinearMap_ext`, `KaehlerDifferential.symmetricPower_hom_ext`: such maps
  are determined by their values on differentials.
* `TensorProduct.inductionOn_symmetricPower_kaehlerDifferential`: induction on
  `M ⊗[A] Symⁿ_A Ω[A⁄R]`.
* `MultilinearMap.liftKaehlerDifferential_comp_D`,
  `MultilinearMap.liftSymmetricPowerKaehlerDifferential_tprod_D`: the values on differentials.
-/

public section

noncomputable section

open Function
open scoped TensorProduct

namespace KaehlerDifferential

section Ext

variable {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommMonoid N] [Module A N]

/-- Multilinear maps on Kähler differentials are determined by their values on differentials. -/
theorem multilinearMap_ext {ι : Type*} [Finite ι]
    {F G : MultilinearMap (RingHom.id A) (fun _ : ι ↦ Ω[A⁄R]) N}
    (h : ∀ a : ι → A, F (D R A ∘ a) = G (D R A ∘ a)) : F = G :=
  MultilinearMap.ext_of_span_eq_top (g := fun _ ↦ D R A) (fun _ ↦ span_range_derivation R A)
    fun a ↦ h a

variable (R A) in
/-- The symmetric power of the Kähler differentials is spanned by symmetric products of
differentials. -/
theorem span_tprod_D_eq_top (ι : Type*) [Finite ι] :
    Submodule.span A (Set.range fun a : ι → A ↦ ⨂ₛ[A] i, D R A (a i)) = ⊤ :=
  SymmetricPower.span_tprod_comp_eq_top_of_span_eq_top (span_range_derivation R A)

/-- Linear maps on symmetric powers of Kähler differentials are determined by their values on
symmetric products of differentials. -/
theorem symmetricPower_hom_ext {ι : Type*} [Finite ι] {F G : Sym[A] ι Ω[A⁄R] →ₗ[A] N}
    (h : ∀ a : ι → A, F (⨂ₛ[A] i, D R A (a i)) = G (⨂ₛ[A] i, D R A (a i))) : F = G :=
  LinearMap.ext_on_range (span_tprod_D_eq_top R A ι) h

/-- Linear maps on `M ⊗ Sym Ω[A⁄R]` are determined by their values on the tensors of elements of `M`
with symmetric products of differentials. -/
theorem tensorSymmetricPower_hom_ext {ι M : Type*} [Finite ι] [AddCommMonoid M] [Module A M]
    {F G : M ⊗[A] Sym[A] ι Ω[A⁄R] →ₗ[A] N}
    (h : ∀ (x : M) (a : ι → A),
      F (x ⊗ₜ (⨂ₛ[A] i, D R A (a i))) = G (x ⊗ₜ (⨂ₛ[A] i, D R A (a i)))) : F = G :=
  TensorProduct.ext <| LinearMap.ext fun x ↦ symmetricPower_hom_ext fun a ↦ h x a

/-- Induction on `M ⊗ Sym Ω[A⁄R]`: a property holds for all its elements if it holds for the tensors
of elements of `M` with symmetric products of differentials and is preserved under addition. -/
@[elab_as_elim]
theorem _root_.TensorProduct.inductionOn_symmetricPower_kaehlerDifferential {ι M : Type*}
    [Finite ι] [AddCommMonoid M] [Module A M]
    {motive : M ⊗[A] Sym[A] ι Ω[A⁄R] → Prop} (t : M ⊗[A] Sym[A] ι Ω[A⁄R])
    (tmul_tprod_D : ∀ (x : M) (a : ι → A), motive (x ⊗ₜ (⨂ₛ[A] i, D R A (a i))))
    (add : ∀ t u, motive t → motive u → motive (t + u)) : motive t := by
  have hspan : ⨆ a : ι → A, Submodule.span A {⨂ₛ[A] i, D R A (a i)} = ⊤ := by
    rw [← Submodule.span_range_eq_iSup, span_tprod_D_eq_top]
  induction t using TensorProduct.inductionOn_iSup hspan with
  | zero => simpa using tmul_tprod_D 0 0
  | tmul a x s hs =>
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [← TensorProduct.smul_tmul]
    exact tmul_tprod_D (b • x) a
  | add t u ht hu => exact add t u ht hu

end Ext

end KaehlerDifferential

namespace MultilinearMap

open KaehlerDifferential (D)

section Lift

variable {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Existence of the lift of a multiderivation, by induction on the number of arguments. -/
private theorem exists_liftKaehlerDifferential {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    ∃ F : MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ Ω[A⁄R]) N,
      ∀ a : Fin n → A, F (D R A ∘ a) = f a := by
  induction n with
  | zero =>
    exact ⟨MultilinearMap.constOfIsEmpty _ _ (f 0), fun a ↦ congrArg f (Subsingleton.elim 0 a)⟩
  | succ n ih =>
    -- Lift the last `n` arguments, for each value of the first one.
    have hf' (b : A) (a : Fin n → A) (i : Fin n) (x y : A) :
        f.curryLeft b (update a i (x * y)) =
          x • f.curryLeft b (update a i y) + y • f.curryLeft b (update a i x) := by
      simpa only [MultilinearMap.curryLeft_apply, Fin.cons_update] using
        hf (Fin.cons b a) i.succ x y
    choose G hG using fun b ↦ ih (f.curryLeft b) (hf' b)
    -- The result is a derivation in the first argument, so it factors through `Ω[A⁄R]`.
    let δ : Derivation R A (MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ Ω[A⁄R]) N) :=
      Derivation.mk'
        { toFun := G
          map_add' := fun x y ↦ KaehlerDifferential.multilinearMap_ext fun a ↦ by simp [hG]
          map_smul' := fun r x ↦ KaehlerDifferential.multilinearMap_ext fun a ↦ by simp [hG] }
        fun x y ↦ KaehlerDifferential.multilinearMap_ext fun a ↦ by
          simpa [hG, Fin.update_cons_zero] using hf (Fin.cons 0 a) 0 x y
    have : IsScalarTower R A (MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ Ω[A⁄R]) N) :=
      ⟨fun r x F ↦ MultilinearMap.ext fun ω ↦ smul_assoc r x (F ω)⟩
    refine ⟨δ.liftKaehlerDifferential.uncurryLeft, fun a ↦ ?_⟩
    have h : (Fin.tail (D R A ∘ a) : Fin n → Ω[A⁄R]) = D R A ∘ Fin.tail a := rfl
    rw [LinearMap.uncurryLeft_apply, h, comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    exact (hG (a 0) (Fin.tail a)).trans (by simp)

/-- The `A`-multilinear map on `Ω[A⁄R]` induced by a multiderivation `f`, that is, an
`R`-multilinear map on `A` satisfying the Leibniz rule in each argument. It sends
`(da₁, …, daₙ)` to `f (a₁, …, aₙ)`. -/
def liftKaehlerDifferential {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    MultilinearMap (RingHom.id A) (fun _ : Fin n ↦ Ω[A⁄R]) N :=
  (exists_liftKaehlerDifferential f hf).choose

@[simp]
theorem liftKaehlerDifferential_comp_D {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) (a : Fin n → A) :
    f.liftKaehlerDifferential hf (D R A ∘ a) = f a :=
  (exists_liftKaehlerDifferential f hf).choose_spec a

/-- The `A`-linear map `Symⁿ_A Ω[A⁄R] →ₗ[A] N` induced by a symmetric multiderivation `f`, sending
`da₁ ⋯ daₙ` to `f (a₁, …, aₙ)`. -/
def liftSymmetricPowerKaehlerDifferential {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (hsymm : ∀ (a : Fin n → A) (σ : Equiv.Perm (Fin n)), f (a ∘ σ) = f a) :
    Sym[A]^n Ω[A⁄R] →ₗ[A] N :=
  SymmetricPower.lift (f.liftKaehlerDifferential hf) fun σ ↦
    KaehlerDifferential.multilinearMap_ext fun a ↦
      (liftKaehlerDifferential_comp_D f hf (a ∘ σ)).trans <|
        (hsymm a σ).trans (liftKaehlerDifferential_comp_D f hf a).symm

@[simp]
theorem liftSymmetricPowerKaehlerDifferential_tprod_D {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (hsymm : ∀ (a : Fin n → A) (σ : Equiv.Perm (Fin n)), f (a ∘ σ) = f a) (a : Fin n → A) :
    f.liftSymmetricPowerKaehlerDifferential hf hsymm (⨂ₛ[A] i, D R A (a i)) = f a := by
  rw [liftSymmetricPowerKaehlerDifferential, SymmetricPower.lift_tprod]
  exact liftKaehlerDifferential_comp_D f hf a

end Lift

end MultilinearMap
