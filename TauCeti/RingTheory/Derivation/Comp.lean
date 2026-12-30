/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic

/-!
# Transport of derivations along compatible maps

For an algebra map `f : A →ₐ[k] S`, a derivation of `S` with values in `M` induces
a derivation of `A` with values in `N` whenever a linear map `q : M →ₗ[k] N`
intertwines the two actions along `f`. This includes evaluation at a point, where
the action on the target factors through a homomorphism to the residue field.

For a fixed algebra `A`, an `A`-linear map `g : M → N` pushes derivations with values in `M` forward
to derivations with values in `N` (`LinearMap.compDer`). When `g` is injective, so is this map
(`LinearMap.compDer_injective`), and a derivation with values in `N` lies in its image exactly when
all its values lie in the range of `g` (`LinearMap.mem_range_compDer_iff`).
-/

public section

namespace AlgHom

variable {k A S M N : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
  [CommSemiring S] [Algebra k S] [AddCommMonoid M] [AddCommMonoid N]
  [Module k M] [Module S M] [SMulCommClass k S M]
  [Module k N] [Module A N] [SMulCommClass k A N]
  (f : A →ₐ[k] S) (q : M →ₗ[k] N) (hq : ∀ a m, q (f a • m) = a • q m)

/-- Restrict a derivation along `f` and push its values forward by `q`.
The compatibility `hq` suffices even when the module structures on `M` and `N`
are not given by scalar towers over `k`. -/
def derivationComp : Derivation k S M →ₗ[k] Derivation k A N where
  toFun D := {
    toLinearMap := q ∘ₗ (D : S →ₗ[k] M) ∘ₗ f.toLinearMap
    map_one_eq_zero' := by
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe,
        AlgHom.toLinearMap_apply, map_one, Derivation.map_one_eq_zero, map_zero]
    leibniz' a b := by
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe, AlgHom.toLinearMap_apply,
        map_mul, Derivation.leibniz, map_add, hq] }
  map_add' D E := by
    apply Derivation.ext
    intro a
    exact map_add q (D (f a)) (E (f a))
  map_smul' c D := by
    apply Derivation.ext
    intro a
    exact map_smul q c (D (f a))

@[simp]
theorem derivationComp_apply (D : Derivation k S M) (a : A) :
    f.derivationComp q hq D a = q (D (f a)) :=
  (rfl)

/-- Transporting along the identity algebra map and the identity linear map is the identity. -/
@[simp]
theorem derivationComp_id :
    (AlgHom.id k A).derivationComp (LinearMap.id : N →ₗ[k] N) (fun _ _ ↦ by simp) =
      LinearMap.id := by
  ext D a
  rw [LinearMap.id_apply, derivationComp_apply, LinearMap.id_apply, AlgHom.id_apply]

/-- Transporting along the zero linear map is zero. -/
@[simp]
theorem derivationComp_zero :
    f.derivationComp (0 : M →ₗ[k] N) (fun _ _ ↦ by simp) = 0 := by
  ext D a
  simp

/-- Transporting derivations along compatible maps is functorial in `(f, q)`. -/
theorem derivationComp_comp {T P : Type*} [CommSemiring T] [Algebra k T]
    [AddCommMonoid P] [Module k P] [Module T P] [SMulCommClass k T P]
    (g : S →ₐ[k] T) (q' : P →ₗ[k] M) (hq' : ∀ s p, q' (g s • p) = s • q' p) :
    (g.comp f).derivationComp (q.comp q')
        (fun a p ↦ by rw [LinearMap.comp_apply, AlgHom.comp_apply, hq', hq,
          LinearMap.comp_apply]) =
      (f.derivationComp q hq).comp (g.derivationComp q' hq') := by
  ext D a
  simp

end AlgHom

namespace LinearMap

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
  {g : M →ₗ[A] N}

/-- Pushing derivations forward along an injective `A`-linear map is injective. -/
theorem compDer_injective (hg : Function.Injective g) :
    Function.Injective (g.compDer (R := R)) := fun _ _ h ↦
  Derivation.ext fun a ↦ hg (by simpa using Derivation.congr_fun h a)

/-- For an injective `A`-linear map `g : M → N`, a derivation with values in `N` is the pushforward
of one with values in `M` exactly when all its values lie in the range of `g`. -/
theorem mem_range_compDer_iff (hg : Function.Injective g) {d : Derivation R A N} :
    d ∈ range (g.compDer (R := R)) ↔ ∀ a, d a ∈ range g := by
  refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨d, rfl⟩ a
    exact ⟨d a, by simp⟩
  · let T : A →ₗ[R] M := codRestrictOfInjective d.toLinearMap (g.restrictScalars R) hg hd
    have hT (a : A) : g (T a) = d a :=
      codRestrictOfInjective_comp_apply d.toLinearMap (g.restrictScalars R) hg hd a
    refine ⟨⟨T, hg ?_, fun a b ↦ hg ?_⟩, Derivation.ext fun a ↦ ?_⟩
    · rw [hT, map_zero, d.map_one_eq_zero]
    · rw [hT, d.leibniz, map_add, map_smul, map_smul, hT, hT]
    · simpa using hT a

end LinearMap
