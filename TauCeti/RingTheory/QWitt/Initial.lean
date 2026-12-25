/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QWitt.Basic
public import TauCeti.RingTheory.QWitt.System

/-!
# q-Witt vectors form the initial q-FV-system

Let `S` be a truncation set. For varying `m ∈ S` the rings `qW_m(R)` of q-Witt vectors, with their
Frobenius and Verschiebung maps, form a q-FV-system over `R`. This file shows that it is initial:
it has exactly one morphism to every q-FV-system over `R` indexed by `S`.

## Main definitions

* `TauCeti.QWittVector.system S R`: the q-FV-system of the rings `qW_m(R)`, `m ∈ S`.
* `TauCeti.QWittVector.systemHom Φ`: the morphism from it to a q-FV-system `Φ`.
* `TauCeti.QWittVector.mapSystemHom f`: the morphism of q-FV-systems induced by a homomorphism `f`
  of coefficient rings.

## Main results

* `TauCeti.QWittVector.instUniqueSystemHom`: there is exactly one morphism from `system S R` to a
  q-FV-system over `R`.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.2, Definition 2.8 and
  Lemmas 2.9–2.10.
-/

public section

noncomputable section

namespace TauCeti

open BigWitt TruncationSet QCrys

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

namespace QFVSystem

variable {E : S → Type*} [∀ m, CommRing (E m)] (Φ : QFVSystem S R E)

/-- The relation `[d/e]_{q ^ e} V_{m/d}(x) = V_{m/e}(F_{d/e}(x))`, for `x ∈ W_d(R)`, holds in every
q-FV-system. -/
theorem qInteger_mul_structureMap_divisorsVerschiebung {d e m : S} (hd : (d : ℕ) ∈ divisors m)
    (he : (e : ℕ) ∈ divisors d) (x : BigWittVector (divisors d) R) :
    qInteger (Φ.q m ^ (e : ℕ)) (d / e) *
        Φ.structureMap m (BigWittVector.divisorsVerschiebung hd x) =
      Φ.structureMap m (BigWittVector.divisorsVerschiebung (mem_divisors_trans he hd)
        (BigWittVector.divisorsFrobenius he x)) := by
  rw [← BigWittVector.divisorsVerschiebung_divisorsVerschiebung he hd,
    ← Φ.verschiebung_structureMap, ← Φ.verschiebung_structureMap, ← Φ.verschiebung_structureMap,
    ← Φ.frobenius_structureMap, Φ.verschiebung_frobenius, Φ.verschiebung_qInteger_mul]

end QFVSystem

namespace QWittVector

variable (S R) in
/-- The q-FV-system formed by the rings `qW_m(R)` for `m` in a truncation set `S`. -/
@[expose, simps]
def system : QFVSystem S R fun m ↦ QWittVector m R where
  structureMap m := ofWitt m R
  q m := q m R
  frobenius := frobenius
  verschiebung := verschiebung
  q_pow _ := q_pow_self
  frobenius_q := frobenius_q
  verschiebung_q_mul := verschiebung_q_mul
  frobenius_structureMap := frobenius_ofWitt
  verschiebung_structureMap := verschiebung_ofWitt
  frobenius_verschiebung := frobenius_verschiebung
  verschiebung_frobenius := verschiebung_frobenius

@[simp]
theorem system_restrict (h : T ≤ S) : (system S R).restrict h = system T R :=
  rfl

variable {E : S → Type*} [∀ m, CommRing (E m)] (Φ : QFVSystem S R E)

/-- The component `qW_m(R) → E_m` of the morphism to a q-FV-system. -/
private def systemHomApp (m : S) : QWittVector m R →+* E m :=
  lift (Φ.structureMap m) (Φ.q m)
    (fun d hd x ↦ by
      have hdS : d ∈ S := S.mem_of_dvd m.property (mem_divisors.1 hd).1
      rw [← Φ.verschiebung_structureMap (d := ⟨d, hdS⟩) hd]
      exact Φ.q_pow_sub_one_mul_verschiebung (d := ⟨d, hdS⟩) hd _)
    (fun d e hd he x ↦ by
      have hdS : d ∈ S := S.mem_of_dvd m.property (mem_divisors.1 hd).1
      exact Φ.qInteger_mul_structureMap_divisorsVerschiebung (d := ⟨d, hdS⟩)
        (e := ⟨e, S.mem_of_dvd hdS (mem_divisors.1 he).1⟩) hd he x)

private theorem systemHomApp_ofWitt (m : S) (x : BigWittVector (divisors m) R) :
    systemHomApp Φ m (ofWitt m R x) = Φ.structureMap m x :=
  lift_ofWitt ..

private theorem systemHomApp_q (m : S) : systemHomApp Φ m (q m R) = Φ.q m :=
  lift_q ..

/-- The morphism from the q-FV-system of q-Witt vectors to a q-FV-system `Φ` over `R`. -/
def systemHom : QFVSystem.Hom (system S R) Φ where
  app := systemHomApp Φ
  app_structureMap := systemHomApp_ofWitt Φ
  app_q := systemHomApp_q Φ
  app_frobenius h x := by
    induction x using induction_on with
    | q_pow_mul n a => simp [systemHomApp_ofWitt, systemHomApp_q]
    | add x y hx hy => simp only [map_add, hx, hy]
  app_verschiebung {d m} h x := by
    induction x using induction_on with
    | q_pow_mul n a =>
      simp [systemHomApp_ofWitt, systemHomApp_q]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- **Initiality of q-Witt vectors**: there is exactly one morphism from the q-FV-system of q-Witt
vectors of `R` to a q-FV-system over `R`. -/
instance instUniqueSystemHom : Unique (QFVSystem.Hom (system S R) Φ) where
  default := systemHom Φ
  uniq g := QFVSystem.Hom.ext <| funext fun m ↦ ringHom_ext
    (RingHom.ext fun x ↦ (g.app_structureMap m x).trans ((systemHom Φ).app_structureMap m x).symm)
    ((g.app_q m).trans ((systemHom Φ).app_q m).symm)

/-! ### Values of a morphism out of `system S R`

`simp` rewrites the fields of `system S R` to the maps between the rings `qW_m(R)`, so the
compatibilities of a morphism are restated here for these maps. -/

section Hom

variable {Φ} (g : QFVSystem.Hom (system S R) Φ)

@[simp]
theorem hom_app_ofWitt (m : S) (x : BigWittVector (divisors m) R) :
    g.app m (ofWitt m R x) = Φ.structureMap m x :=
  g.app_structureMap m x

@[simp]
theorem hom_app_q (m : S) : g.app m (q m R) = Φ.q m :=
  g.app_q m

@[simp]
theorem hom_app_frobenius {d m : S} (h : (d : ℕ) ∈ divisors m) (x : QWittVector m R) :
    g.app d (frobenius h x) = Φ.frobenius h (g.app m x) :=
  g.app_frobenius h x

@[simp]
theorem hom_app_verschiebung {d m : S} (h : (d : ℕ) ∈ divisors m) (x : QWittVector d R) :
    g.app m (verschiebung h x) = Φ.verschiebung h (g.app d x) :=
  g.app_verschiebung h x

end Hom

variable (S) in
/-- The morphism of q-FV-systems over `R` induced by a ring homomorphism `f : R →+* R'`, where the
q-Witt vectors of `R'` are considered as a q-FV-system over `R` through `f`. -/
@[expose, simps]
def mapSystemHom (f : R →+* R') :
    QFVSystem.Hom (system S R) ((system S R').comap f) where
  app m := map m f
  app_structureMap _ := map_ofWitt f
  app_q _ := map_q f
  app_frobenius h x := (frobenius_map h f x).symm
  app_verschiebung h x := (verschiebung_map h f x).symm

end QWittVector

end TauCeti
