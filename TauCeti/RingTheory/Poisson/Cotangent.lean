/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.RingTheory.Kaehler.LieDeriv
public import TauCeti.RingTheory.Poisson.Basic
import TauCeti.Algebra.LieRinehartAlgebra.Hom

/-!
# The cotangent Lie–Rinehart algebra of a Poisson algebra

Let `π` be a Poisson bracket on a commutative `R`-algebra `A`. Sending `da` to the Hamiltonian
derivation `{a, ·}` defines an `A`-linear map `π♯ : Ω[A⁄R] → Derivation R A A`, and `π` induces the
alternating form `⟨α, β⟩ = β(π♯α)` on `Ω[A⁄R]`. The Koszul bracket

`[α, β] = L_{π♯α} β - L_{π♯β} α - d⟨α, β⟩`

makes `Ω[A⁄R]` a Lie–Rinehart algebra over `(R, A)` with anchor `π♯`. It is the only skew-symmetric
bracket that is additive in the second argument and satisfies `[da, db] = d{a, b}` and
`[α, a β] = a [α, β] + (π♯α)(a) β`. A Poisson homomorphism `A → B` induces a morphism of these
Lie–Rinehart algebras.

No hypothesis on `A` is needed: the module `Ω[A⁄R]` need not be projective or finite. This is the
algebraic version of the cotangent Lie algebroid of a Poisson manifold.

## Main definitions

* `TauCeti.PoissonBracket.sharp`: the Hamiltonian map `π♯ : Ω[A⁄R] →ₗ[A] Derivation R A A`.
* `TauCeti.PoissonBracket.pairing`: the form on `Ω[A⁄R]` with `⟨da, db⟩ = {a, b}`.
* `TauCeti.PoissonBracket.koszulBracket`: the Koszul bracket on `Ω[A⁄R]`, an `R`-bilinear map.
* `TauCeti.PoissonBracket.Cotangent`: the module `Ω[A⁄R]` with the instances
  `LieRing`, `LieAlgebra`, `LieRingModule`, `LieRinehartRing` and `LieRinehartAlgebra` given by `π`.
  The identification with `Ω[A⁄R]` is `TauCeti.PoissonBracket.ofKaehler`, and the universal
  derivation is `TauCeti.PoissonBracket.d`.
* `TauCeti.PoissonBracket.Cotangent.lift`: the morphism of Lie–Rinehart algebras from the cotangent
  Lie–Rinehart algebra to `L` induced by a derivation `A → L` compatible with the brackets and
  anchors.
* `TauCeti.PoissonBracket.IsPoissonHom.cotangentMap`: the morphism of Lie–Rinehart algebras induced
  by a Poisson homomorphism.

## Main results

* `TauCeti.PoissonBracket.koszulBracket_D_D`,
  `TauCeti.PoissonBracket.koszulBracket_smul_right`: the Koszul bracket on exact differentials and
  its Leibniz rule.
* `TauCeti.PoissonBracket.d_lie_d`: `⁅da, db⁆ = d{a, b}`.
* `TauCeti.PoissonBracket.anchor_ofKaehler`: the anchor is the Hamiltonian map.
* `TauCeti.PoissonBracket.eq_lie_of_leibniz`: uniqueness of the bracket.
* `TauCeti.PoissonBracket.Cotangent.eq_lift`: uniqueness of the induced morphism.
* `TauCeti.PoissonBracket.IsPoissonHom.cotangentMap_id`,
  `TauCeti.PoissonBracket.IsPoissonHom.cotangentMap_comp`: functoriality.

## References

* J. Huebschmann, *Poisson cohomology and quantization*, J. Reine Angew. Math. 408 (1990), 57–113,
  Theorem 3.8 and Addendum 3.8.4.
-/

public section

open KaehlerDifferential

namespace TauCeti.PoissonBracket

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-! ### The Hamiltonian map and the pairing on differentials -/

section Sharp

variable (π : PoissonBracket R A)

/-- The **Hamiltonian map** `π♯ : Ω[A⁄R] → Derivation R A A` of a Poisson bracket: the `A`-linear
map sending `da` to the Hamiltonian derivation `{a, ·}`. -/
noncomputable def sharp : Ω[A⁄R] →ₗ[A] Derivation R A A :=
  π.toDerivation.liftKaehlerDifferential

/-- The Hamiltonian map sends `da` to the Hamiltonian derivation of `a`. -/
@[simp]
theorem sharp_D (a : A) : π.sharp (D R A a) = π a :=
  π.toDerivation.liftKaehlerDifferential_comp_D a

/-- The Hamiltonian map of the zero Poisson bracket is zero. -/
@[simp]
theorem sharp_zero : (0 : PoissonBracket R A).sharp = 0 := by
  ext a b
  simp

/-- The `A`-bilinear form on `Ω[A⁄R]` with `⟨da, db⟩ = {a, b}`: the value of `β` on the Hamiltonian
derivation of `α`. -/
noncomputable def pairing : Ω[A⁄R] →ₗ[A] Ω[A⁄R] →ₗ[A] A :=
  (linearMapEquivDerivation R A).symm.toLinearMap ∘ₗ π.sharp

/-- The defining formula of the pairing. -/
theorem pairing_apply (α β : Ω[A⁄R]) :
    π.pairing α β = (π.sharp α).liftKaehlerDifferential β := (rfl)

/-- The form on `Ω[A⁄R]` induced by the zero Poisson bracket is zero. -/
@[simp]
theorem pairing_zero : (0 : PoissonBracket R A).pairing = 0 := by simp [pairing]

/-- Pairing with `da` on the right evaluates the Hamiltonian derivation at `a`. -/
@[simp]
theorem pairing_D_right (α : Ω[A⁄R]) (a : A) : π.pairing α (D R A a) = π.sharp α a := by
  simp [pairing_apply]

/-- The form on `Ω[A⁄R]` induced by a Poisson bracket is skew-symmetric. -/
theorem pairing_skew (α β : Ω[A⁄R]) : -π.pairing β α = π.pairing α β := by
  have h : -π.pairing.flip = π.pairing := by
    ext a b
    simp [π.apply_skew]
  exact LinearMap.congr_fun₂ h α β

/-- The form on `Ω[A⁄R]` induced by a Poisson bracket is alternating. -/
theorem isAlt_pairing : π.pairing.IsAlt := fun α ↦ by
  induction α using KaehlerDifferential.inductionOn with
  | D a => simp
  | smul b α ih => simp [ih]
  | add α β ih₁ ih₂ => simp [ih₁, ih₂, ← π.pairing_skew α β]

end Sharp

/-! ### The bracket on differentials -/

section Koszul

variable (π : PoissonBracket R A)

/-- The **Koszul bracket** `L_{π♯α} β - L_{π♯β} α - d⟨α, β⟩` of two differentials, as an
`R`-bilinear map. It is the bracket of the Lie–Rinehart algebra `π.Cotangent`. -/
noncomputable def koszulBracket : Ω[A⁄R] →ₗ[R] Ω[A⁄R] →ₗ[R] Ω[A⁄R] :=
  let L : Ω[A⁄R] →ₗ[R] Module.End R Ω[A⁄R] :=
    { toFun α := (π.sharp α).kaehlerLieDeriv (π.sharp α).D_apply_algebraMap_eq_zero
      map_add' α β := by
        simp only [map_add]
        exact Derivation.kaehlerLieDeriv_add _ _
      map_smul' r α := by
        simp only [LinearMap.map_smul_of_tower]
        exact Derivation.smul_kaehlerLieDeriv r _ }
  L - L.flip - (π.pairing.restrictScalars₁₂ R R).compr₂ (D R A).toLinearMap

/-- The defining formula of the Koszul bracket. -/
theorem koszulBracket_def (α β : Ω[A⁄R]) :
    π.koszulBracket α β =
      (π.sharp α).kaehlerLieDeriv (π.sharp α).D_apply_algebraMap_eq_zero β -
        (π.sharp β).kaehlerLieDeriv (π.sharp β).D_apply_algebraMap_eq_zero α -
        D R A (π.pairing α β) := (rfl)

/-- The Koszul bracket of the zero Poisson bracket is zero. -/
@[simp]
theorem koszulBracket_zero : (0 : PoissonBracket R A).koszulBracket = 0 :=
  LinearMap.ext₂ fun α β ↦ by simp [koszulBracket_def]

/-- The Koszul bracket is skew-symmetric. -/
theorem koszulBracket_skew (α β : Ω[A⁄R]) : -π.koszulBracket β α = π.koszulBracket α β := by
  rw [koszulBracket_def, koszulBracket_def, ← π.pairing_skew β α, map_neg]
  abel

/-- The Koszul bracket is alternating. -/
@[simp]
theorem koszulBracket_self (α : Ω[A⁄R]) : π.koszulBracket α α = 0 := by
  simp [koszulBracket_def, π.isAlt_pairing.self_eq_zero α]

/-- The Leibniz rule `[α, a β] = a [α, β] + (π♯α)(a) β` for the Koszul bracket. -/
@[simp]
theorem koszulBracket_smul_right (α : Ω[A⁄R]) (a : A) (β : Ω[A⁄R]) :
    π.koszulBracket α (a • β) = a • π.koszulBracket α β + π.sharp α a • β := by
  simp only [koszulBracket_def, LinearMap.map_smul, Derivation.kaehlerLieDeriv_smul, smul_eq_mul,
    Derivation.leibniz, smul_sub, Derivation.kaehlerLieDeriv_smul_derivation_apply,
    ← π.pairing_apply β α, ← π.pairing_skew β α, neg_smul]
  abel

/-- The Leibniz rule `[a α, β] = a [α, β] - (π♯β)(a) α` for the Koszul bracket. -/
@[simp]
theorem koszulBracket_smul_left (a : A) (α β : Ω[A⁄R]) :
    π.koszulBracket (a • α) β = a • π.koszulBracket α β - π.sharp β a • α := by
  rw [← koszulBracket_skew, koszulBracket_smul_right, ← π.koszulBracket_skew α β, smul_neg]
  abel

/-- The bracket with an exact differential `da` is the Lie derivative along `{a, ·}`. -/
@[simp]
theorem koszulBracket_D_left (a : A) (β : Ω[A⁄R]) :
    π.koszulBracket (D R A a) β = (π a).kaehlerLieDeriv (π a).D_apply_algebraMap_eq_zero β := by
  have h := Derivation.kaehlerLieDeriv_congr (π.sharp (D R A a)).D_apply_algebraMap_eq_zero
    (π a).D_apply_algebraMap_eq_zero (π.sharp_D a)
  rw [koszulBracket_def, h, Derivation.kaehlerLieDeriv_D, ← π.pairing_skew, pairing_D_right,
    map_neg]
  abel

-- With low priority, `simp` first uses the rules for `[da, β]` and `[a α, β]`, which keep the
-- order of the arguments.
/-- The bracket with an exact differential `db` on the right is minus the Lie derivative along
`{b, ·}`. -/
@[simp low]
theorem koszulBracket_D_right (α : Ω[A⁄R]) (b : A) :
    π.koszulBracket α (D R A b) =
      -(π b).kaehlerLieDeriv (π b).D_apply_algebraMap_eq_zero α := by
  rw [← koszulBracket_skew, koszulBracket_D_left]

/-- The bracket of exact differentials is `[da, db] = d{a, b}`. -/
theorem koszulBracket_D_D (a b : A) : π.koszulBracket (D R A a) (D R A b) = D R A (π a b) := by
  rw [koszulBracket_D_left, Derivation.kaehlerLieDeriv_D]

/-- The Hamiltonian map carries the bracket of differentials to the commutator of derivations. -/
@[simp]
theorem sharp_koszulBracket (α β : Ω[A⁄R]) :
    π.sharp (π.koszulBracket α β) = ⁅π.sharp α, π.sharp β⁆ := by
  have step (α : Ω[A⁄R]) (h : ∀ b, π.sharp (π.koszulBracket α (D R A b)) = ⁅π.sharp α, π b⁆)
      (β : Ω[A⁄R]) : π.sharp (π.koszulBracket α β) = ⁅π.sharp α, π.sharp β⁆ := by
    induction β using KaehlerDifferential.inductionOn with
    | D b => rw [h, sharp_D]
    | smul b β ih =>
      rw [koszulBracket_smul_right, map_add, LinearMap.map_smul, LinearMap.map_smul, ih,
        LinearMap.map_smul, LieRinehartRing.leibniz_smul_right, Derivation.bracket_eq_fun]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, lie_add]
  refine step α (fun b ↦ ?_) β
  rw [← koszulBracket_skew, map_neg, step (D R A b) (fun c ↦ ?_) α, sharp_D, lie_skew]
  rw [koszulBracket_D_D, sharp_D, sharp_D, π.map_apply]

/-- The Jacobi identity for the Koszul bracket, in the form of a Leibniz rule. -/
theorem koszulBracket_leibniz_lie (α β γ : Ω[A⁄R]) :
    π.koszulBracket α (π.koszulBracket β γ) =
      π.koszulBracket (π.koszulBracket α β) γ + π.koszulBracket β (π.koszulBracket α γ) := by
  -- Both sides satisfy the same Leibniz rule in `γ`, so it is enough to take `γ` exact.
  have step (α β : Ω[A⁄R])
      (h : ∀ c, π.koszulBracket α (π.koszulBracket β (D R A c)) =
        π.koszulBracket (π.koszulBracket α β) (D R A c) +
          π.koszulBracket β (π.koszulBracket α (D R A c))) (γ : Ω[A⁄R]) :
      π.koszulBracket α (π.koszulBracket β γ) =
        π.koszulBracket (π.koszulBracket α β) γ + π.koszulBracket β (π.koszulBracket α γ) := by
    induction γ using KaehlerDifferential.inductionOn with
    | D c => exact h c
    | smul c γ ih =>
      simp only [koszulBracket_smul_right, map_add, ih, sharp_koszulBracket,
        Derivation.commutator_apply, sub_smul, smul_add]
      abel
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel
  -- For `α = da` the operators are Lie derivatives.
  have hD (a : A) (β γ : Ω[A⁄R]) : π.koszulBracket (D R A a) (π.koszulBracket β γ) =
      π.koszulBracket (π.koszulBracket (D R A a) β) γ +
        π.koszulBracket β (π.koszulBracket (D R A a) γ) := by
    refine step _ _ (fun c ↦ ?_) γ
    have h := LinearMap.congr_fun ((Derivation.kaehlerLieDeriv_congr
      (π (π a c)).D_apply_algebraMap_eq_zero _ (π.map_apply a c)).trans
        (Derivation.kaehlerLieDeriv_commutator (π a).D_apply_algebraMap_eq_zero
          (π c).D_apply_algebraMap_eq_zero)) β
    rw [koszulBracket_D_D, ← koszulBracket_skew _ β, ← koszulBracket_skew _ β,
      ← koszulBracket_skew _ _ (D R A c), map_neg]
    simp only [koszulBracket_D_left]
    rw [h, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    abel
  refine step α β (fun c ↦ ?_) γ
  have h := hD c α β
  rw [← koszulBracket_skew _ β (D R A c), ← koszulBracket_skew _ _ (D R A c),
    ← koszulBracket_skew _ α (D R A c), map_neg, map_neg, h,
    ← koszulBracket_skew _ (π.koszulBracket (D R A c) α) β]
  abel

end Koszul

/-! ### The Lie–Rinehart algebra -/

/-- The **cotangent Lie–Rinehart algebra** of a Poisson bracket `π` on `A`: the module `Ω[A⁄R]` of
differentials with the bracket such that `⁅da, db⁆ = d{a, b}` and with the Hamiltonian map as
anchor. It is a type synonym, since the bracket depends on `π`. -/
def Cotangent (_π : PoissonBracket R A) : Type _ := Ω[A⁄R]

section Cotangent

variable (π : PoissonBracket R A)

noncomputable instance : AddCommGroup π.Cotangent := inferInstanceAs (AddCommGroup Ω[A⁄R])

noncomputable instance {S : Type*} [CommRing S] [Algebra S A] [SMulCommClass R S A] :
    Module S π.Cotangent := inferInstanceAs (Module S Ω[A⁄R])

instance : IsScalarTower R A π.Cotangent := inferInstanceAs (IsScalarTower R A Ω[A⁄R])

/-- The identification of the module of differentials with the cotangent Lie–Rinehart algebra. -/
noncomputable def ofKaehler : Ω[A⁄R] ≃ₗ[A] π.Cotangent := .refl A _

/-- The universal derivation with values in the cotangent Lie–Rinehart algebra. -/
noncomputable def d : Derivation R A π.Cotangent := π.ofKaehler.toLinearMap.compDer (D R A)

/-- The identification with the module of differentials carries `da` to `da`. -/
@[simp]
theorem ofKaehler_D (a : A) : π.ofKaehler (D R A a) = π.d a := (rfl)

/-- The inverse of the identification with the module of differentials carries `da` to `da`. -/
@[simp]
theorem ofKaehler_symm_d (a : A) : π.ofKaehler.symm (π.d a) = D R A a := (rfl)

/-- Induction for elements of the cotangent Lie–Rinehart algebra. -/
@[elab_as_elim]
theorem Cotangent.inductionOn {π : PoissonBracket R A} {motive : π.Cotangent → Prop}
    (x : π.Cotangent) (d : ∀ a, motive (π.d a))
    (smul : ∀ (a : A) (x), motive x → motive (a • x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨α, rfl⟩ := π.ofKaehler.surjective x
  induction α using KaehlerDifferential.inductionOn with
  | D a => exact π.ofKaehler_D a ▸ d a
  | smul a α ih => exact LinearEquiv.map_smul π.ofKaehler a α ▸ smul a _ ih
  | add α β ih₁ ih₂ => exact map_add π.ofKaehler α β ▸ add _ _ ih₁ ih₂

noncomputable instance : LieRing π.Cotangent where
  bracket x y := π.ofKaehler (π.koszulBracket (π.ofKaehler.symm x) (π.ofKaehler.symm y))
  add_lie x y z := by rw [map_add, map_add, LinearMap.add_apply, map_add]
  lie_add x y z := by rw [map_add, map_add, map_add]
  lie_self x := by rw [koszulBracket_self, map_zero]
  leibniz_lie x y z := by
    simp only [LinearEquiv.symm_apply_apply, ← map_add, ← koszulBracket_leibniz_lie]

/-- The bracket of the cotangent Lie–Rinehart algebra is the Koszul bracket. -/
@[simp]
theorem ofKaehler_lie_ofKaehler (α β : Ω[A⁄R]) :
    ⁅π.ofKaehler α, π.ofKaehler β⁆ = π.ofKaehler (π.koszulBracket α β) := (rfl)

/-- The bracket of the cotangent Lie–Rinehart algebra, read in the module of differentials. -/
@[simp]
theorem ofKaehler_symm_lie (x y : π.Cotangent) :
    π.ofKaehler.symm ⁅x, y⁆ = π.koszulBracket (π.ofKaehler.symm x) (π.ofKaehler.symm y) := (rfl)

/-- The bracket of exact differentials is `⁅da, db⁆ = d{a, b}`. -/
@[simp]
theorem d_lie_d (a b : A) : ⁅π.d a, π.d b⁆ = π.d (π a b) := by
  simp only [← ofKaehler_D, ofKaehler_lie_ofKaehler, koszulBracket_D_D]

/-- The bracket with `da` is the Lie derivative along the Hamiltonian derivation `{a, ·}`. -/
@[simp]
theorem d_lie_ofKaehler (a : A) (β : Ω[A⁄R]) :
    ⁅π.d a, π.ofKaehler β⁆ =
      π.ofKaehler ((π a).kaehlerLieDeriv (π a).D_apply_algebraMap_eq_zero β) := by
  rw [← ofKaehler_D, ofKaehler_lie_ofKaehler, koszulBracket_D_left]

/-- The bracket with `db` on the right is minus the Lie derivative along `{b, ·}`. -/
@[simp]
theorem ofKaehler_lie_d (α : Ω[A⁄R]) (b : A) :
    ⁅π.ofKaehler α, π.d b⁆ =
      -π.ofKaehler ((π b).kaehlerLieDeriv (π b).D_apply_algebraMap_eq_zero α) := by
  rw [← ofKaehler_D, ofKaehler_lie_ofKaehler, koszulBracket_D_right, map_neg]

/-- The cotangent Lie–Rinehart algebra acts on `A` through the Hamiltonian map. -/
noncomputable instance : LieRingModule π.Cotangent A where
  bracket x a := π.sharp (π.ofKaehler.symm x) a
  add_lie x y a := by simp
  lie_add x a b := by simp
  leibniz_lie x y a := by
    rw [ofKaehler_symm_lie, sharp_koszulBracket, Derivation.commutator_apply, sub_add_cancel]

/-- The action of the cotangent Lie–Rinehart algebra on `A` is given by the Hamiltonian map. -/
theorem lie_def (x : π.Cotangent) (a : A) : ⁅x, a⁆ = π.sharp (π.ofKaehler.symm x) a := (rfl)

/-- A differential `α` acts on `A` by the derivation `π♯α`. -/
@[simp]
theorem ofKaehler_lie (α : Ω[A⁄R]) (a : A) : ⁅π.ofKaehler α, a⁆ = π.sharp α a := by
  rw [lie_def, LinearEquiv.symm_apply_apply]

/-- The differential `da` acts on `A` by the Hamiltonian derivation `{a, ·}`. -/
@[simp]
theorem d_lie (a b : A) : ⁅π.d a, b⁆ = π a b := by rw [lie_def, ofKaehler_symm_d, sharp_D]

instance : LieRinehartRing A π.Cotangent where
  lie_smul_eq_mul' a b x := by simp [lie_def]
  leibniz_mul_right' x a b := by simp [lie_def, mul_comm b]
  leibniz_smul_right' x y a := π.ofKaehler.symm.injective <| by
    rw [ofKaehler_symm_lie, LinearEquiv.map_smul, koszulBracket_smul_right, map_add,
      LinearEquiv.map_smul, LinearEquiv.map_smul, ofKaehler_symm_lie, lie_def]

noncomputable instance : LieAlgebra R π.Cotangent where
  lie_smul r x y := by
    rw [← algebraMap_smul A r y, LieRinehartRing.leibniz_smul_right, lie_def,
      Derivation.map_algebraMap, zero_smul, add_zero, algebraMap_smul]

instance : LieRinehartAlgebra R A π.Cotangent where
  smul_lie r x a := by
    rw [← algebraMap_smul A r x, LieRinehartRing.lie_smul_eq_mul, Algebra.smul_def]
  lie_smul r x a := by rw [lie_def, lie_def, Derivation.map_smul]

/-- The anchor of the cotangent Lie–Rinehart algebra is the Hamiltonian map. -/
@[simp]
theorem anchor_ofKaehler (α : Ω[A⁄R]) :
    LieRinehartAlgebra.anchor R A π.Cotangent (π.ofKaehler α) = π.sharp α := by
  ext a
  simp

/-- The anchor sends `da` to the Hamiltonian derivation `{a, ·}`. -/
@[simp]
theorem anchor_d (a : A) : LieRinehartAlgebra.anchor R A π.Cotangent (π.d a) = π a := by
  ext b
  simp

/-- A skew-symmetric biadditive map on the cotangent Lie–Rinehart algebra which is linear over `A`
in its second argument vanishes when it vanishes on exact differentials. -/
private theorem eq_zero_of_skew_of_smul_right {M : Type*} [AddCommGroup M] [Module A M]
    {γ : π.Cotangent → π.Cotangent → M} (hskew : ∀ x y, γ x y = -γ y x)
    (hadd : ∀ x y z, γ x (y + z) = γ x y + γ x z) (hsmul : ∀ x (a : A) y, γ x (a • y) = a • γ x y)
    (hd : ∀ a b, γ (π.d a) (π.d b) = 0) (x y : π.Cotangent) : γ x y = 0 := by
  have step (x : π.Cotangent) (h : ∀ b, γ x (π.d b) = 0) (y : π.Cotangent) : γ x y = 0 := by
    induction y using Cotangent.inductionOn with
    | d b => exact h b
    | smul a y ih => rw [hsmul, ih, smul_zero]
    | add y z ihy ihz => rw [hadd, ihy, ihz, add_zero]
  exact step x (fun b ↦ by rw [hskew, step (π.d b) (hd b) x, neg_zero]) y

/-- **Uniqueness of the bracket on differentials.** A skew-symmetric bracket, additive in its second
argument, that satisfies the Leibniz rule for the Hamiltonian map and `[da, db] = d{a, b}` is the
bracket of the cotangent Lie–Rinehart algebra. -/
theorem eq_lie_of_leibniz {β : π.Cotangent → π.Cotangent → π.Cotangent}
    (hskew : ∀ x y, β x y = -β y x) (hadd : ∀ x y z, β x (y + z) = β x y + β x z)
    (hsmul : ∀ x (a : A) y, β x (a • y) = a • β x y + ⁅x, a⁆ • y)
    (hd : ∀ a b, β (π.d a) (π.d b) = π.d (π a b)) (x y : π.Cotangent) : β x y = ⁅x, y⁆ :=
  sub_eq_zero.mp <| eq_zero_of_skew_of_smul_right π (γ := fun x y ↦ β x y - ⁅x, y⁆)
    (fun x y ↦ by rw [hskew, ← lie_skew]; abel)
    (fun x y z ↦ by rw [hadd, lie_add]; abel)
    (fun x a y ↦ by rw [hsmul, LieRinehartRing.leibniz_smul_right, smul_sub]; abel)
    (fun a b ↦ by rw [hd, d_lie_d, sub_self]) x y

end Cotangent

/-! ### Morphisms out of the cotangent Lie–Rinehart algebra -/

namespace Cotangent

variable {π : PoissonBracket R A} {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Two morphisms from the cotangent Lie–Rinehart algebra over the same homomorphism of algebras
agree when they agree on exact differentials. -/
@[ext high]
theorem hom_ext {σ : A →ₐ[R] B} [Module B L] [LieRingModule L B]
    {f g : LieRinehartAlgebra.Hom σ π.Cotangent L}
    (h : ∀ a, f (π.d a) = g (π.d a)) : f = g :=
  LieRinehartAlgebra.Hom.ext fun x ↦ by
    induction x using Cotangent.inductionOn with
    | d a => exact h a
    | smul a x ih => rw [f.map_smul_apply, g.map_smul_apply, ih]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

variable [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- The linear map on the cotangent Lie–Rinehart algebra induced by a derivation. -/
private noncomputable def liftLinear (D : Derivation R A L) : π.Cotangent →ₗ[A] L :=
  D.liftKaehlerDifferential ∘ₗ π.ofKaehler.symm.toLinearMap

private theorem liftLinear_d (D : Derivation R A L) (a : A) : liftLinear D (π.d a) = D a := by
  simp [liftLinear]

/-- The induced linear map is compatible with the actions on `A` if the derivation is. -/
private theorem liftLinear_lie_apply {D : Derivation R A L} (hact : ∀ a b, ⁅D a, b⁆ = π a b)
    (x : π.Cotangent) (a : A) : ⁅liftLinear D x, a⁆ = ⁅x, a⁆ := by
  induction x using Cotangent.inductionOn with
  | d b => rw [liftLinear_d, hact, d_lie]
  | smul b x ih => rw [map_smul, LieRinehartRing.lie_smul_eq_mul, ih,
      LieRinehartRing.lie_smul_eq_mul]
  | add x y ihx ihy => rw [map_add, add_lie, add_lie, ihx, ihy]

/-- The induced linear map preserves brackets if the derivation is compatible with the actions on
`A` and with the brackets. -/
private theorem liftLinear_lie {D : Derivation R A L} (hact : ∀ a b, ⁅D a, b⁆ = π a b)
    (hlie : ∀ a b, ⁅D a, D b⁆ = D (π a b)) (x y : π.Cotangent) :
    liftLinear D ⁅x, y⁆ = ⁅liftLinear D x, liftLinear D y⁆ :=
  sub_eq_zero.mp <| eq_zero_of_skew_of_smul_right π
    (γ := fun x y ↦ liftLinear D ⁅x, y⁆ - ⁅liftLinear D x, liftLinear D y⁆)
    (fun x y ↦ by rw [← lie_skew, map_neg, ← lie_skew (liftLinear D x)]; abel)
    (fun x y z ↦ by rw [lie_add, map_add, map_add, lie_add]; abel)
    (fun x a y ↦ by
      rw [LieRinehartRing.leibniz_smul_right, map_add, map_smul, map_smul, map_smul,
        LieRinehartRing.leibniz_smul_right, liftLinear_lie_apply hact, smul_sub]
      abel)
    (fun a b ↦ by rw [d_lie_d, liftLinear_d, liftLinear_d, liftLinear_d, hlie, sub_self]) x y

/-- **The universal property of the cotangent Lie–Rinehart algebra.** Let `L` be a Lie–Rinehart
algebra over `A` and let `D : A → L` be a derivation such that `D a` acts on `A` as the Hamiltonian
derivation `{a, ·}` and `⁅D a, D b⁆ = D {a, b}`. Then `da ↦ D a` extends to a morphism of
Lie–Rinehart algebras from the cotangent Lie–Rinehart algebra to `L`. -/
noncomputable def lift (D : Derivation R A L) (hact : ∀ a b, ⁅D a, b⁆ = π a b)
    (hlie : ∀ a b, ⁅D a, D b⁆ = D (π a b)) :
    LieRinehartAlgebra.Hom (.id R A) π.Cotangent L where
  toFun := liftLinear D
  map_add' := map_add _
  map_smul' r x := by
    rw [← algebraMap_smul A r x, map_smul, RingHom.id_apply, algebraMap_smul]
  map_lie' {x y} := liftLinear_lie hact hlie x y
  map_smul_apply' := map_smul (liftLinear D)
  apply_lie' a x := (liftLinear_lie_apply hact x a).symm

section Lift

variable (D : Derivation R A L) (hact : ∀ a b, ⁅D a, b⁆ = π a b)
  (hlie : ∀ a b, ⁅D a, D b⁆ = D (π a b))

/-- The induced morphism is the linear map on differentials induced by the derivation. -/
@[simp]
theorem lift_ofKaehler (α : Ω[A⁄R]) :
    lift D hact hlie (π.ofKaehler α) = D.liftKaehlerDifferential α := (rfl)

/-- The induced morphism sends `da` to `D a`. -/
@[simp]
theorem lift_d (a : A) : lift D hact hlie (π.d a) = D a :=
  liftLinear_d D a

/-- The induced morphism is the only one with the given values on exact differentials. -/
theorem eq_lift {f : LieRinehartAlgebra.Hom (.id R A) π.Cotangent L} (h : ∀ a, f (π.d a) = D a) :
    f = lift D hact hlie :=
  hom_ext fun a ↦ by rw [h, lift_d]

end Lift

end Cotangent

/-! ### Functoriality -/

namespace IsPoissonHom

variable {π : PoissonBracket R A} {ρ : PoissonBracket R B} {σ : PoissonBracket R C}
  {f : A →ₐ[R] B}

/-- The Hamiltonian maps are compatible with a Poisson homomorphism. -/
theorem map_sharp (hf : IsPoissonHom π ρ f) (α : Ω[A⁄R]) (a : A) :
    f (π.sharp α a) = ρ.sharp (mapSemilinear f α) (f a) := by
  induction α using KaehlerDifferential.inductionOn with
  | D b => rw [mapSemilinear_D, sharp_D, sharp_D, hf.map_apply]
  | smul b α ih => simp only [mapSemilinear_smul, LinearMap.map_smul, smul_apply, smul_eq_mul,
      map_mul, ih]
  | add _ _ ih₁ ih₂ => simp only [map_add, add_apply, ih₁, ih₂]

/-- The pairings on differentials are compatible with a Poisson homomorphism. -/
theorem map_pairing (hf : IsPoissonHom π ρ f) (α β : Ω[A⁄R]) :
    f (π.pairing α β) = ρ.pairing (mapSemilinear f α) (mapSemilinear f β) := by
  induction β using KaehlerDifferential.inductionOn with
  | D b => rw [mapSemilinear_D, pairing_D_right, pairing_D_right, hf.map_sharp]
  | smul b β ih => simp only [mapSemilinear_smul, LinearMap.map_smul, smul_eq_mul, map_mul, ih]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- The Koszul brackets are compatible with a Poisson homomorphism. -/
theorem map_koszulBracket (hf : IsPoissonHom π ρ f) (α β : Ω[A⁄R]) :
    mapSemilinear f (π.koszulBracket α β) =
      ρ.koszulBracket (mapSemilinear f α) (mapSemilinear f β) := by
  rw [koszulBracket_def, koszulBracket_def, map_sub, map_sub, mapSemilinear_D, hf.map_pairing,
    Derivation.mapSemilinear_kaehlerLieDeriv f _ _ (hf.map_sharp α),
    Derivation.mapSemilinear_kaehlerLieDeriv f _ _ (hf.map_sharp β)]

/-- **Functoriality of the cotangent Lie–Rinehart algebra**: a Poisson homomorphism `f : A → B`
induces the morphism `a db ↦ f(a) d(f b)` of Lie–Rinehart algebras over `f`. -/
noncomputable def cotangentMap (hf : IsPoissonHom π ρ f) :
    LieRinehartAlgebra.Hom f π.Cotangent ρ.Cotangent where
  toFun x := ρ.ofKaehler (mapSemilinear f (π.ofKaehler.symm x))
  map_add' _ _ := by simp only [map_add]
  map_smul' r x := by
    rw [← algebraMap_smul A r x, LinearEquiv.map_smul, mapSemilinear_smul, f.commutes,
      LinearEquiv.map_smul, RingHom.id_apply, algebraMap_smul]
  map_lie' {x y} := by rw [ofKaehler_symm_lie, hf.map_koszulBracket, ofKaehler_lie_ofKaehler]
  map_smul_apply' a x := by
    simp only [LieHom.coe_mk, LinearEquiv.map_smul, mapSemilinear_smul]
  apply_lie' a x := by rw [LieHom.coe_mk, lie_def, hf.map_sharp, ofKaehler_lie]

/-- The induced morphism is the map of differentials along `f`. -/
@[simp]
theorem cotangentMap_ofKaehler (hf : IsPoissonHom π ρ f) (α : Ω[A⁄R]) :
    hf.cotangentMap (π.ofKaehler α) = ρ.ofKaehler (mapSemilinear f α) := (rfl)

/-- The induced morphism sends `da` to `d(f a)`. -/
@[simp]
theorem cotangentMap_d (hf : IsPoissonHom π ρ f) (a : A) :
    hf.cotangentMap (π.d a) = ρ.d (f a) := by
  rw [← ofKaehler_D, cotangentMap_ofKaehler, mapSemilinear_D, ofKaehler_D]

/-- The identity induces the identity of the cotangent Lie–Rinehart algebra. -/
@[simp]
theorem cotangentMap_id (π : PoissonBracket R A) :
    (IsPoissonHom.id π).cotangentMap = LieRinehartAlgebra.Hom.id :=
  LieRinehartAlgebra.Hom.ext fun x ↦ by
    obtain ⟨α, rfl⟩ := π.ofKaehler.surjective x
    rw [cotangentMap_ofKaehler, mapSemilinear_id_apply, LieRinehartAlgebra.Hom.id_apply]

/-- The construction of `cotangentMap` is compatible with composition. -/
theorem cotangentMap_comp {g : B →ₐ[R] C} (hg : IsPoissonHom ρ σ g) (hf : IsPoissonHom π ρ f) :
    (hg.comp hf).cotangentMap = hf.cotangentMap.comp hg.cotangentMap :=
  LieRinehartAlgebra.Hom.ext fun x ↦ by
    obtain ⟨α, rfl⟩ := π.ofKaehler.surjective x
    simp only [cotangentMap_ofKaehler, mapSemilinear_comp_apply, LieRinehartAlgebra.Hom.comp_apply]

end IsPoissonHom

end TauCeti.PoissonBracket
