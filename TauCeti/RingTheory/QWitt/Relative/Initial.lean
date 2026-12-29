/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QWitt.Relative.Basic
public import TauCeti.RingTheory.QWitt.Relative.System

/-!
# Relative q-Witt vectors form the initial relative q-FV-system

Let `A` be a commutative ring with an arithmetic `Λ`-structure, `R` a commutative `A`-algebra and
`S` a truncation set. The rings `qW_m(R/A)` for `m ∈ S` form a relative q-FV-system over `R/A`. This
file shows that it is initial: it has exactly one morphism to every relative q-FV-system over `R/A`
indexed by `S`.

Two consequences are the relation between `qW_m(R/A)` and the comparison map
`c_m : qW_m(A) → A[q] / (q ^ m - 1)`, and the computation `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` for every
`Λ`-ring `A`. By contrast, for the absolute q-Witt vectors `c_m` need not be bijective.

## Main definitions

* `TauCeti.RelativeQWittVector.system Λ S R`: the relative q-FV-system of the rings `qW_m(R/A)`.
* `TauCeti.RelativeQWittVector.systemHom Φ`: the morphism from it to a relative q-FV-system `Φ`.
* `TauCeti.RelativeQWittVector.mapSystemHom`: the morphism induced by a homomorphism of
  `A`-algebras.
* `TauCeti.RelativeQWittVector.ofAdjoinRoot`: the homomorphism of `A`-algebras
  `A[q] / (q ^ m - 1) → qW_m(R/A)`.
* `TauCeti.RelativeQWittVector.selfEquiv`: the isomorphism `qW_m(A/A) ≃ A[q] / (q ^ m - 1)`.

## Main results

* `TauCeti.RelativeQWittVector.instUniqueSystemHom`: there is exactly one morphism from
  `system Λ S R` to a relative q-FV-system over `R/A`.
* `TauCeti.RelativeQWittVector.ofQWitt_map_algebraMap`: `y = c_m(y)` in `qW_m(R/A)` for
  `y ∈ qW_m(A)`.
* `TauCeti.RelativeQWittVector.ofQWitt_verschiebung_mul_map`: `V_{m/d}(x y) = V_{m/d}(x) c_d(y)` in
  `qW_m(R/A)` for `x ∈ qW_d(R)` and `y ∈ qW_d(A)`.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.5, Definition 2.40 and
  Lemmas 2.41–2.42.
-/

public section

noncomputable section

namespace TauCeti

open AdjoinRoot BigWitt Polynomial TruncationSet

variable {A : Type*} [CommRing A] (Λ : ArithmeticLambdaStructure A) {S T : TruncationSet}
  {R R' : Type*} [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R']

namespace RelativeQWittVector

variable (S R) in
/-- The relative q-FV-system formed by the rings `qW_m(R/A)` for `m` in a truncation set `S`. -/
@[expose, simps]
def system : RelativeQFVSystem Λ S R fun m ↦ RelativeQWittVector Λ m R where
  structureMap m := (ofQWitt Λ m R).comp (QWittVector.ofWitt m R)
  q m := q Λ m R
  frobenius h := (frobenius h).toRingHom
  verschiebung h := (verschiebung h).toAddMonoidHom
  q_pow _ := q_pow_self
  frobenius_q h := by simp
  verschiebung_q_mul h x := by simp
  frobenius_structureMap h x := by simp
  verschiebung_structureMap h x := by simp
  frobenius_verschiebung h x := by simp
  verschiebung_frobenius h x := by simp
  frobenius_algebraMap h a := by simp
  verschiebung_smul h a x := by simp
  structureMap_truncatedCoaction m a := by
    rw [RingHom.comp_apply, ← Λ.qWittCoaction_apply, ofQWitt_qWittCoaction]

@[simp]
theorem system_restrict (h : T ≤ S) : (system Λ S R).restrict h = system Λ T R :=
  rfl

variable {Λ}
variable {E : S → Type*} [∀ m, CommRing (E m)] [∀ m, Algebra A (E m)]
  (Φ : RelativeQFVSystem Λ S R E)

/-- The component `qW_m(R/A) → E_m` of the morphism to a relative q-FV-system. -/
private def systemHomApp (m : S) : RelativeQWittVector Λ m R →ₐ[A] E m :=
  lift ((QWittVector.systemHom Φ.toQFVSystem).app m) fun d h a x ↦ by
    have hd : d ∈ S := S.mem_of_dvd m.property (mem_divisors.1 h).1
    rw [QWittVector.hom_app_verschiebung _ (d := ⟨d, hd⟩) h,
      QWittVector.hom_app_verschiebung _ (d := ⟨d, hd⟩) h, map_mul, Λ.qWittCoaction_apply,
      QWittVector.hom_app_ofWitt _ ⟨d, hd⟩, Φ.structureMap_truncatedCoaction ⟨d, hd⟩,
      ← Algebra.smul_def, Φ.verschiebung_smul]

private theorem systemHomApp_ofQWitt (m : S) (x : QWittVector m R) :
    systemHomApp Φ m (ofQWitt Λ m R x) = (QWittVector.systemHom Φ.toQFVSystem).app m x :=
  lift_ofQWitt ..

/-- The morphism from the relative q-FV-system of relative q-Witt vectors to a relative q-FV-system
`Φ` over `R/A`. -/
def systemHom : RelativeQFVSystem.Hom (system Λ S R) Φ where
  app m := (systemHomApp Φ m).toRingHom
  app_structureMap m x := by simp [systemHomApp_ofQWitt]
  app_q m := (congrArg (systemHomApp Φ m) (ofQWitt_q Λ).symm).trans <|
    (systemHomApp_ofQWitt Φ m _).trans (QWittVector.hom_app_q _ m)
  app_frobenius h x := by
    induction x using induction_on with
    | smul_ofQWitt a x => simp [systemHomApp_ofQWitt]
    | add x y hx hy => simp only [map_add, hx, hy]
  app_verschiebung h x := by
    induction x using induction_on with
    | smul_ofQWitt a x => simp [systemHomApp_ofQWitt]
    | add x y hx hy => simp only [map_add, hx, hy]
  app_algebraMap m a := by simp

section Hom

variable {Φ} (g : RelativeQFVSystem.Hom (system Λ S R) Φ)

/-- A morphism out of `system Λ S R` restricts to the morphism out of the q-FV-system of absolute
q-Witt vectors. -/
@[simp]
theorem hom_app_ofQWitt (m : S) (x : QWittVector m R) :
    g.app m (ofQWitt Λ m R x) = (QWittVector.systemHom Φ.toQFVSystem).app m x := by
  induction x using QWittVector.induction_on with
  | q_pow_mul n w =>
    have hq : g.app m (q Λ m R) = Φ.q m := g.app_q m
    have hw : g.app m (ofQWitt Λ m R (QWittVector.ofWitt m R w)) = Φ.structureMap m w :=
      g.app_structureMap m w
    simp [hq, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! `simp` rewrites the fields of `system Λ S R` to the maps between the rings `qW_m(R/A)`, so the
compatibilities of a morphism are restated here for these maps. They are the same statements, by
the definition of `system`. -/

@[simp]
theorem hom_app_q (m : S) : g.app m (q Λ m R) = Φ.q m :=
  g.app_q m

@[simp]
theorem hom_app_teichmuller (m : S) (r : R) :
    g.app m (teichmuller Λ m r) = Φ.structureMap m (BigWittVector.teichmuller _ r) := by
  rw [← ofQWitt_teichmuller, hom_app_ofQWitt, QWittVector.hom_app_teichmuller]

@[simp]
theorem hom_app_frobenius {d m : S} (h : (d : ℕ) ∈ divisors m) (x : RelativeQWittVector Λ m R) :
    g.app d (frobenius h x) = Φ.frobenius h (g.app m x) :=
  g.app_frobenius h x

@[simp]
theorem hom_app_verschiebung {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : RelativeQWittVector Λ d R) :
    g.app m (verschiebung h x) = Φ.verschiebung h (g.app d x) :=
  g.app_verschiebung h x

end Hom

/-- **Initiality of relative q-Witt vectors**: there is exactly one morphism from the relative
q-FV-system of relative q-Witt vectors of `R/A` to a relative q-FV-system over `R/A`. -/
instance instUniqueSystemHom : Unique (RelativeQFVSystem.Hom (system Λ S R) Φ) where
  default := systemHom Φ
  uniq g := RelativeQFVSystem.Hom.ext <| funext fun m ↦ ringHom_ext
    (RingHom.ext fun x ↦ (hom_app_ofQWitt g m x).trans (hom_app_ofQWitt (systemHom Φ) m x).symm)
    (RingHom.ext fun a ↦ (g.app_algebraMap m a).trans ((systemHom Φ).app_algebraMap m a).symm)

variable (Λ S) in
/-- The morphism of relative q-FV-systems over `R/A` induced by a homomorphism of `A`-algebras
`f : R →ₐ[A] R'`, where the relative q-Witt vectors of `R'/A` are considered as a relative
q-FV-system over `R/A` through `f`. -/
def mapSystemHom (f : R →ₐ[A] R') :
    RelativeQFVSystem.Hom (system Λ S R) ((system Λ S R').comap f) where
  app m := map m (.id Λ) (f : R →+* R') (by simp)
  app_structureMap m x := by simp
  app_q m := by simp
  app_frobenius h x := by simp
  app_verschiebung h x := by simp
  app_algebraMap m a := by simp

@[simp]
theorem mapSystemHom_app (f : R →ₐ[A] R') (m : S) :
    (mapSystemHom Λ S f).app m = map (m : ℕ) (.id Λ) (f : R →+* R') (by simp) :=
  (rfl)

/-! ### Comparison with `A[q] / (q ^ m - 1)` -/

variable (Λ R) in
/-- The homomorphism of `A`-algebras `A[q] / (q ^ m - 1) → qW_m(R/A)` with `q ↦ q`. -/
def ofAdjoinRoot (m : ℕ) : AdjoinRoot (X ^ m - 1 : A[X]) →ₐ[A] RelativeQWittVector Λ m R :=
  liftAlgHom _ (Algebra.ofId A _) (q Λ m R) (by simp)

@[simp]
theorem ofAdjoinRoot_root (m : ℕ) : ofAdjoinRoot Λ R m (root _) = q Λ m R :=
  liftAlgHom_root ..

@[simp]
theorem ofAdjoinRoot_of (m : ℕ) (a : A) :
    ofAdjoinRoot Λ R m (of _ a) = algebraMap A (RelativeQWittVector Λ m R) a :=
  (ofAdjoinRoot Λ R m).commutes a

@[simp]
theorem system_scalarHom (m : S) : (system Λ S R).scalarHom m = ofAdjoinRoot Λ R m :=
  AdjoinRoot.algHom_ext (((system Λ S R).scalarHom_root m).trans (ofAdjoinRoot_root (m : ℕ)).symm)

/-- In `qW_m(R/A)` the image of `y ∈ qW_m(A)` is equal to the image of `c_m(y)`. -/
@[simp]
theorem ofQWitt_map_algebraMap (m : ℕ+) (y : QWittVector m A) :
    ofQWitt Λ m R (QWittVector.map m (algebraMap A R) y) =
      ofAdjoinRoot Λ R m (Λ.qComparison m y) := by
  have h := (system Λ ⊤ R).systemHom_app_map_algebraMap m (mem_top.2 m.pos) y
  rw [system_scalarHom] at h
  exact (hom_app_ofQWitt (.id (system Λ ⊤ R)) ⟨m, mem_top.2 m.pos⟩ _).trans h

/-- The relation `V_{m/d}(x y) = V_{m/d}(x) c_d(y)` in `qW_m(R/A)`, for `x ∈ qW_d(R)` and
`y ∈ qW_d(A)`. On the right hand side `c_d(y)` can be replaced by any representative
`z ∈ A[q] / (q ^ m - 1)`, as `q ^ d - 1` kills the image of `V_{m/d}`. -/
theorem ofQWitt_verschiebung_mul_map {d m : ℕ+} (h : (d : ℕ) ∈ divisors m) (x : QWittVector d R)
    (y : QWittVector d A) {z : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])}
    (hz : algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) z = Λ.qComparison d y) :
    ofQWitt Λ m R (QWittVector.verschiebung h (x * QWittVector.map d (algebraMap A R) y)) =
      ofQWitt Λ m R (QWittVector.verschiebung h x) * ofAdjoinRoot Λ R m z := by
  have hF := (system Λ ⊤ R).frobenius_scalarHom (d := ⟨d, mem_top.2 d.pos⟩)
    (m := ⟨m, mem_top.2 m.pos⟩) h z
  rw [system_scalarHom, system_scalarHom] at hF
  have hF' : frobenius h (ofAdjoinRoot Λ R m z) = ofAdjoinRoot Λ R d (Λ.qComparison d y) :=
    hF.trans (congrArg _ hz)
  rw [← verschiebung_ofQWitt, map_mul, ofQWitt_map_algebraMap, ← hF', mul_comm,
    verschiebung_frobenius_mul, verschiebung_ofQWitt, mul_comm]

variable (Λ) in
/-- **The relative q-Witt vectors of `A/A`.** For every `Λ`-ring `A`, the `A`-algebra `qW_m(A/A)` is
`A[q] / (q ^ m - 1)`, by the comparison map `c_m`. -/
def selfEquiv (m : ℕ+) : RelativeQWittVector Λ m A ≃ₐ[A] AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) :=
  AlgEquiv.ofAlgHom (systemHomApp Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩)
    (ofAdjoinRoot Λ A m)
    (AdjoinRoot.algHom_ext <|
      (congrArg _ (ofAdjoinRoot_root (m : ℕ))).trans <|
        ((systemHom Λ.relativeComparisonSystem).app_q ⟨m, mem_top.2 m.pos⟩).trans <| by
          rw [Λ.relativeComparisonSystem_toQFVSystem, Λ.comparisonSystem_q, AlgHom.id_apply])
    (RelativeQWittVector.algHom_ext <| RingHom.ext fun x ↦ by
      have hx := ofQWitt_map_algebraMap (Λ := Λ) (R := A) m x
      rw [Algebra.algebraMap_self, QWittVector.map_id, RingHom.id_apply] at hx
      refine (congrArg (ofAdjoinRoot Λ A m) ?_).trans hx.symm
      exact (systemHomApp_ofQWitt Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩ x).trans
        (Λ.systemHom_relativeComparisonSystem_app m x))

/-- On the image of `qW_m(A)` the isomorphism `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` is `c_m`. -/
@[simp]
theorem selfEquiv_ofQWitt (m : ℕ+) (x : QWittVector m A) :
    selfEquiv Λ m (ofQWitt Λ m A x) = Λ.qComparison m x :=
  (systemHomApp_ofQWitt Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩ x).trans
    (Λ.systemHom_relativeComparisonSystem_app m x)

@[simp]
theorem selfEquiv_symm_apply (m : ℕ+) (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    (selfEquiv Λ m).symm x = ofAdjoinRoot Λ A m x :=
  (rfl)

@[simp]
theorem selfEquiv_q (m : ℕ+) : selfEquiv Λ m (q Λ m A) = root _ := by
  rw [← ofQWitt_q, selfEquiv_ofQWitt, Λ.qComparison_q]

end RelativeQWittVector

end TauCeti
