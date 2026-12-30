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
    systemHomApp Φ m (ofQWitt Λ m R x) = (QWittVector.systemHom Φ.toQFVSystem).app m x := by
  rw [systemHomApp, lift_ofQWitt]

private theorem systemHomApp_q (m : S) : systemHomApp Φ m (q Λ m R) = Φ.q m := by
  rw [← ofQWitt_q, systemHomApp_ofQWitt, QWittVector.hom_app_q]

/-- The morphism from the relative q-FV-system of relative q-Witt vectors to a relative q-FV-system
`Φ` over `R/A`. -/
def systemHom : RelativeQFVSystem.Hom (system Λ S R) Φ where
  app m := (systemHomApp Φ m).toRingHom
  app_structureMap m x := by simp [systemHomApp_ofQWitt]
  app_q m := by simp [systemHomApp_q]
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

/-! `simp` rewrites the fields of `system Λ S R` to the maps between the rings `qW_m(R/A)`, so the
compatibilities of a morphism are restated here for these maps. They are the same statements, by
the definition of `system`. -/

@[simp]
theorem hom_app_q (m : S) : g.app m (q Λ m R) = Φ.q m :=
  g.app_q m

/-- A morphism out of `system Λ S R` restricts to the morphism out of the q-FV-system of absolute
q-Witt vectors. -/
@[simp]
theorem hom_app_ofQWitt (m : S) (x : QWittVector m R) :
    g.app m (ofQWitt Λ m R x) = (QWittVector.systemHom Φ.toQFVSystem).app m x := by
  induction x using QWittVector.induction_on with
  | q_pow_mul n w =>
    have hw : g.app m (ofQWitt Λ m R (QWittVector.ofWitt m R w)) = Φ.structureMap m w := by
      simpa using g.app_structureMap m w
    simp [hw]
  | add x y hx hy => simp only [map_add, hx, hy]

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

/-- For the relative q-FV-system of relative q-Witt vectors, the morphism out of the absolute q-Witt
vectors consists of the structure maps `qW_m(R) → qW_m(R/A)`. -/
@[simp]
theorem systemHom_system_app (m : S) :
    (QWittVector.systemHom (system Λ S R).toQFVSystem).app m = ofQWitt Λ m R :=
  RingHom.ext fun x ↦ by simpa using (hom_app_ofQWitt (.id (system Λ S R)) m x).symm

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

/-- The maps of systems induced by homomorphisms of `A`-algebras preserve the identity. -/
theorem mapSystemHom_id_app (m : S) :
    (mapSystemHom Λ S (AlgHom.id A R)).app m = RingHom.id (RelativeQWittVector Λ m R) := by
  simp

/-- The maps of systems induced by homomorphisms of `A`-algebras preserve composition. -/
theorem mapSystemHom_comp_app {R'' : Type*} [CommRing R''] [Algebra A R''] (g : R' →ₐ[A] R'')
    (f : R →ₐ[A] R') (m : S) :
    (mapSystemHom Λ S (g.comp f)).app m =
      ((mapSystemHom Λ S g).app m).comp ((mapSystemHom Λ S f).app m) :=
  RingHom.ext fun x ↦ by simp [AlgHom.comp_toRingHom]

/-! ### Comparison with `A[q] / (q ^ m - 1)`

The homomorphism of `A`-algebras `A[q] / (q ^ m - 1) → qW_m(R/A)` with `q ↦ q` is
`(system Λ S R).scalarHom m`, for any truncation set `S` containing `m`. -/

/-- The homomorphism `A[q] / (q ^ m - 1) → qW_m(R/A)` does not depend on the truncation set. -/
theorem system_scalarHom_eq (m : S) :
    (system Λ S R).scalarHom m =
      (system Λ ⊤ R).scalarHom ⟨m, mem_top.2 (S.pos_of_mem m.property)⟩ := by
  rw [← system_restrict Λ (le_top : S ≤ ⊤), RelativeQFVSystem.scalarHom_restrict]

/-- The map `qW_m(R/A) → qW_m(R'/A')` induced by a pair `(f, g)` corresponds to the map
`A[q] / (q ^ m - 1) → A'[q] / (q ^ m - 1)` induced by `f`. -/
@[simp]
theorem map_system_scalarHom {A' R'' : Type*} [CommRing A'] [CommRing R''] [Algebra A' R'']
    {Λ' : ArithmeticLambdaStructure A'} (f : ArithmeticLambdaHom Λ Λ') (g : R →+* R'')
    (hg : ∀ a, g (algebraMap A R a) = algebraMap A' R'' (f a)) (m : S)
    (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    map m f g hg ((system Λ S R).scalarHom m x) =
      (system Λ' S R'').scalarHom m (AdjoinRoot.map (f : A →+* A') _ _ (by simp) x) := by
  suffices (map m f g hg).comp ((system Λ S R).scalarHom m : _ →+* _) =
      ((system Λ' S R'').scalarHom m : _ →+* _).comp
        (AdjoinRoot.map (f : A →+* A') (X ^ (m : ℕ) - 1) (X ^ (m : ℕ) - 1) (by simp)) from
    DFunLike.congr_fun this x
  ext <;> simp

/-- The Frobenius maps of relative q-Witt vectors correspond to the quotient maps
`A[q] / (q ^ m - 1) → A[q] / (q ^ d - 1)`. -/
@[simp]
theorem frobenius_system_scalarHom {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    frobenius h ((system Λ S R).scalarHom m x) = (system Λ S R).scalarHom d
      (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) x) := by
  simpa using (system Λ S R).frobenius_scalarHom h x

/-- The Verschiebung maps of relative q-Witt vectors correspond to the transfers
`A[q] / (q ^ d - 1) → A[q] / (q ^ m - 1)`. -/
@[simp]
theorem verschiebung_system_scalarHom {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : AdjoinRoot (X ^ (d : ℕ) - 1 : A[X])) :
    verschiebung h ((system Λ S R).scalarHom d x) =
      (system Λ S R).scalarHom m (xPowSubOneTransfer (mem_divisors.1 h).1 x) := by
  simpa using (system Λ S R).verschiebung_scalarHom h x

/-- The Verschiebung maps of relative q-Witt vectors are linear over `A[q] / (q ^ m - 1)`. -/
@[simp]
theorem verschiebung_system_scalarHom_mul {d m : S} (h : (d : ℕ) ∈ divisors m)
    (z : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) (x : RelativeQWittVector Λ d R) :
    verschiebung h ((system Λ S R).scalarHom d
        (algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) z) * x) =
      (system Λ S R).scalarHom m z * verschiebung h x := by
  simpa using (system Λ S R).verschiebung_scalarHom_mul h z x

/-- In `qW_m(R/A)` the image of `y ∈ qW_m(A)` is equal to the image of `c_m(y)`. -/
@[simp]
theorem ofQWitt_map_algebraMap (m : ℕ+) (y : QWittVector m A) :
    ofQWitt Λ m R (QWittVector.map m (algebraMap A R) y) =
      (system Λ ⊤ R).scalarHom ⟨m, mem_top.2 m.pos⟩ (Λ.qComparison m y) := by
  rw [← (system Λ ⊤ R).systemHom_app_map_algebraMap m (mem_top.2 m.pos) y, systemHom_system_app]

/-- The relation `V_{m/d}(x y) = V_{m/d}(x) c_d(y)` in `qW_m(R/A)`, for `x ∈ qW_d(R)` and
`y ∈ qW_d(A)`. On the right hand side `c_d(y)` can be replaced by any representative
`z ∈ A[q] / (q ^ m - 1)`, as `q ^ d - 1` kills the image of `V_{m/d}`. -/
theorem ofQWitt_verschiebung_mul_map {d m : ℕ+} (h : (d : ℕ) ∈ divisors m) (x : QWittVector d R)
    (y : QWittVector d A) {z : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])}
    (hz : algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) z = Λ.qComparison d y) :
    ofQWitt Λ m R (QWittVector.verschiebung h (x * QWittVector.map d (algebraMap A R) y)) =
      ofQWitt Λ m R (QWittVector.verschiebung h x) *
        (system Λ ⊤ R).scalarHom ⟨m, mem_top.2 m.pos⟩ z := by
  rw [mul_comm x, ← verschiebung_ofQWitt, map_mul, ofQWitt_map_algebraMap, ← hz,
    verschiebung_system_scalarHom_mul (d := ⟨d, mem_top.2 d.pos⟩) (m := ⟨m, mem_top.2 m.pos⟩) h,
    verschiebung_ofQWitt, mul_comm]

private theorem systemHomApp_relativeComparisonSystem_ofQWitt (m : ℕ+) (x : QWittVector m A) :
    systemHomApp Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩ (ofQWitt Λ m A x) =
      Λ.qComparison m x := by
  rw [systemHomApp_ofQWitt, Λ.relativeComparisonSystem_toQFVSystem,
    Λ.systemHom_comparisonSystem_app]

variable (Λ) in
/-- **The relative q-Witt vectors of `A/A`.** For every `Λ`-ring `A`, the `A`-algebra `qW_m(A/A)` is
`A[q] / (q ^ m - 1)`, by the comparison map `c_m`. -/
def selfEquiv (m : ℕ+) : RelativeQWittVector Λ m A ≃ₐ[A] AdjoinRoot (X ^ (m : ℕ) - 1 : A[X]) :=
  AlgEquiv.ofAlgHom (systemHomApp Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩)
    ((system Λ ⊤ A).scalarHom ⟨m, mem_top.2 m.pos⟩)
    (AdjoinRoot.algHom_ext <| by
      simpa [(system Λ ⊤ A).scalarHom_root ⟨m, mem_top.2 m.pos⟩] using
        systemHomApp_q Λ.relativeComparisonSystem ⟨m, mem_top.2 m.pos⟩)
    (RelativeQWittVector.algHom_ext <| RingHom.ext fun x ↦ by
      have hx : ofQWitt Λ m A x =
          (system Λ ⊤ A).scalarHom ⟨m, mem_top.2 m.pos⟩ (Λ.qComparison m x) := by
        simpa using ofQWitt_map_algebraMap (Λ := Λ) (R := A) m x
      have h := systemHomApp_relativeComparisonSystem_ofQWitt (Λ := Λ) m x
      simp [h, ← hx])

/-- On the image of `qW_m(A)` the isomorphism `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` is `c_m`. -/
@[simp]
theorem selfEquiv_ofQWitt (m : ℕ+) (x : QWittVector m A) :
    selfEquiv Λ m (ofQWitt Λ m A x) = Λ.qComparison m x := by
  rw [selfEquiv, AlgEquiv.ofAlgHom_apply, systemHomApp_relativeComparisonSystem_ofQWitt]

/-- The components of the morphism from the relative q-Witt vectors of `A/A` to the rings
`A[q] / (q ^ m - 1)` are the isomorphisms `qW_m(A/A) ≃ A[q] / (q ^ m - 1)`. -/
@[simp]
theorem systemHom_relativeComparisonSystem_app (m : ℕ+) (x : RelativeQWittVector Λ m A) :
    (systemHom Λ.relativeComparisonSystem).app ⟨m, mem_top.2 m.pos⟩ x = selfEquiv Λ m x := by
  induction x using induction_on with
  | smul_ofQWitt a x =>
    rw [RelativeQFVSystem.Hom.app_smul, hom_app_ofQWitt, map_smul, selfEquiv_ofQWitt,
      Λ.relativeComparisonSystem_toQFVSystem, Λ.systemHom_comparisonSystem_app]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp]
theorem selfEquiv_symm_apply (m : ℕ+) (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    (selfEquiv Λ m).symm x = (system Λ ⊤ A).scalarHom ⟨m, mem_top.2 m.pos⟩ x := by
  rw [selfEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply]

/-- The isomorphism `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` is inverse to the scalar map. -/
@[simp]
theorem selfEquiv_system_scalarHom (m : ℕ+) (hm : (m : ℕ) ∈ S)
    (x : AdjoinRoot (X ^ (m : ℕ) - 1 : A[X])) :
    selfEquiv Λ m ((system Λ S A).scalarHom ⟨m, hm⟩ x) = x := by
  rw [system_scalarHom_eq, ← selfEquiv_symm_apply, AlgEquiv.apply_symm_apply]

/-- The scalar map is inverse to the isomorphism `qW_m(A/A) ≃ A[q] / (q ^ m - 1)`. -/
@[simp]
theorem system_scalarHom_selfEquiv (m : ℕ+) (hm : (m : ℕ) ∈ S) (x : RelativeQWittVector Λ m A) :
    (system Λ S A).scalarHom ⟨m, hm⟩ (selfEquiv Λ m x) = x := by
  rw [system_scalarHom_eq, ← selfEquiv_symm_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem selfEquiv_q (m : ℕ+) : selfEquiv Λ m (q Λ m A) = root _ := by
  rw [← ofQWitt_q, selfEquiv_ofQWitt, Λ.qComparison_q]

@[simp]
theorem selfEquiv_teichmuller (m : ℕ+) (a : A) :
    selfEquiv Λ m (teichmuller Λ m a) = Λ.qComparison m (QWittVector.teichmuller m a) := by
  rw [← ofQWitt_teichmuller, selfEquiv_ofQWitt]

/-- Under `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` the Frobenius maps are the quotient maps. -/
@[simp]
theorem selfEquiv_frobenius {d m : ℕ+} (h : (d : ℕ) ∈ divisors m)
    (x : RelativeQWittVector Λ m A) :
    selfEquiv Λ d (frobenius h x) =
      algHomOfDvd A _ _ (dvd_pow_sub_one_of_dvd (mem_divisors.1 h).1) (selfEquiv Λ m x) := by
  obtain ⟨y, rfl⟩ := (selfEquiv Λ m).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, selfEquiv_symm_apply,
    frobenius_system_scalarHom (d := ⟨d, mem_top.2 d.pos⟩) (m := ⟨m, mem_top.2 m.pos⟩) h,
    selfEquiv_system_scalarHom]

/-- Under `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` the Verschiebung maps are the transfers. -/
@[simp]
theorem selfEquiv_verschiebung {d m : ℕ+} (h : (d : ℕ) ∈ divisors m)
    (x : RelativeQWittVector Λ d A) :
    selfEquiv Λ m (verschiebung h x) =
      xPowSubOneTransfer (mem_divisors.1 h).1 (selfEquiv Λ d x) := by
  obtain ⟨y, rfl⟩ := (selfEquiv Λ d).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, selfEquiv_symm_apply,
    verschiebung_system_scalarHom (d := ⟨d, mem_top.2 d.pos⟩) (m := ⟨m, mem_top.2 m.pos⟩) h,
    selfEquiv_system_scalarHom]

/-- The isomorphisms `qW_m(A/A) ≃ A[q] / (q ^ m - 1)` are natural in the `Λ`-ring `A`. -/
@[simp]
theorem selfEquiv_map {A' : Type*} [CommRing A'] {Λ' : ArithmeticLambdaStructure A'}
    (f : ArithmeticLambdaHom Λ Λ') (g : A →+* A')
    (hg : ∀ a, g (algebraMap A A a) = algebraMap A' A' (f a)) (m : ℕ+)
    (x : RelativeQWittVector Λ m A) :
    selfEquiv Λ' m (map m f g hg x) =
      AdjoinRoot.map (f : A →+* A') _ _ (by simp) (selfEquiv Λ m x) := by
  obtain ⟨y, rfl⟩ := (selfEquiv Λ m).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, selfEquiv_symm_apply,
    map_system_scalarHom f g hg ⟨m, mem_top.2 m.pos⟩, selfEquiv_system_scalarHom]

end RelativeQWittVector

end TauCeti
