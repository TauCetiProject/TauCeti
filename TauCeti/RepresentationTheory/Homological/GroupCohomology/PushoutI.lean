/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

import Mathlib.Tactic.Abel

/-!
# Low-degree cohomology of an amalgamated product

Let `G = PushoutI φ` be the amalgamated product of a family of groups `G i` along homomorphisms
`φ i : H →* G i` from a common base `H` (Mathlib's `Monoid.PushoutI`; no injectivity is assumed),
and let `A` be a `k`-linear representation of `G`. This file computes `H⁰(G, A)` and `H¹(G, A)`
from the factors and the base.

A one-cocycle on `G` is the same as a family of one-cocycles on the factors and a one-cocycle on
the base which agree on `H`: such a family glues (`TauCeti.groupCohomology.pushoutILift`), and a
one-cocycle on `G` is determined by its restrictions
(`TauCeti.groupCohomology.cocycles₁_ext_pushoutI`). The glued cocycle is the translation part of
the affine action of `G` on `A` obtained from the universal property `Monoid.PushoutI.lift`, the
affine actions `v ↦ g • v + f g` of the factors and of the base being compatible on `H`.

From the gluing we obtain the low-degree Mayer–Vietoris sequence of the amalgam,
$$0 → A^G → A^H × ∏_i A^{G_i} → ∏_i A^H → H¹(G, A) → H¹(H, A) × ∏_i H¹(G_i, A),$$
where the first map is the inclusion of invariants (`TauCeti.groupCohomology.pushoutIRes₀`), the
second sends `(w, a)` to `(a i - w)ᵢ` (`TauCeti.groupCohomology.pushoutIDiff₀`), the connecting
map sends `u` to the class of the cocycle that is `g ↦ g • u i - u i` on `G i` and vanishes on
`H` (`TauCeti.groupCohomology.pushoutIδ`), and the last map is restriction
(`TauCeti.groupCohomology.pushoutIRes₁`). It is exact at every displayed term
(`TauCeti.groupCohomology.pushoutIRes₀_injective`,
`TauCeti.groupCohomology.exact_pushoutIRes₀_pushoutIDiff₀`,
`TauCeti.groupCohomology.exact_pushoutIDiff₀_pushoutIδ`,
`TauCeti.groupCohomology.exact_pushoutIδ_pushoutIRes₁`). This is the Mayer–Vietoris sequence of
the tree of groups with a central vertex `H` joined to a vertex `G i` for each `i`, all edge
groups being `H`. For an amalgam `G₁ ∗_H G₂` of two groups, discarding the redundant vertex `H`
gives the classical sequence
`0 → A^G → A^{G₁} × A^{G₂} → A^H → H¹(G, A) → H¹(G₁, A) × H¹(G₂, A)`, with middle map
`(a, b) ↦ a - b`; its connecting map is `u ↦ pushoutIδ (u, 0)`.

When `H¹` of the base and of every factor vanishes, for instance for finite groups whose orders
are invertible in `k` (`groupCohomology.subsingleton_of_isUnit_natCard`), the sequence computes
`H¹(G, A)` as the cokernel of `pushoutIDiff₀`. Over a field, with finitely many factors and `A`
finite-dimensional, this gives
`dim H¹(G, A) + dim A^H + ∑ᵢ dim A^(G i) = |ι| dim A^H + dim A^G`
(`TauCeti.groupCohomology.finrank_H1_pushoutI_add`). Transported along
`SL(2, ℤ) ≅ ℤ/4 ∗_{ℤ/2} ℤ/6` (`TauCeti.ModularGroup.slAmalgamEquiv`), for a complex
representation `W` on which `-1` acts trivially, so that `W^H = W`, this is the formula
`dim H¹(SL(2, ℤ), W) = dim W - dim W^{ℤ/4} - dim W^{ℤ/6} + dim W^{SL(2, ℤ)}`; that transport is
not carried out in this file.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8 (the cohomology exact sequence of an
  amalgam).
* Formally: the affine action used to glue cocycles is the device by which
  `Representation.presentedCocyclesEquiv`, of
  `TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup`, builds cocycles on a
  presented group.
-/

public noncomputable section

open CategoryTheory groupCohomology Monoid Rep

universe u w

namespace TauCeti.groupCohomology

section Affine

variable {k K V : Type*} [CommRing k] [Group K] [AddCommGroup V] [Module k V]

/-- The affine action `v ↦ σ g v + f g` of a function satisfying the cocycle identity, as a group
homomorphism to the permutations of `V`. -/
private def affinePerm (σ : Representation k K V) (f : K → V) (hf1 : f 1 = 0)
    (hf : ∀ g g', f (g * g') = σ g (f g') + f g) : K →* Equiv.Perm V where
  toFun g :=
    { toFun v := σ g v + f g
      invFun v := σ g⁻¹ (v - f g)
      left_inv v := by simp
      right_inv v := by simp }
  map_one' := Equiv.ext fun v ↦ by simp [hf1]
  map_mul' g g' := Equiv.ext fun v ↦ by simp [Equiv.Perm.mul_apply, hf, add_assoc]

private theorem affinePerm_apply (σ : Representation k K V) (f : K → V) (hf1 : f 1 = 0)
    (hf : ∀ g g', f (g * g') = σ g (f g') + f g) (g : K) (v : V) :
    affinePerm σ f hf1 hf g v = σ g v + f g :=
  (rfl)

end Affine

variable {k ι H : Type u} {G : ι → Type u} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

section Cocycles

variable [CommRing k] {A : Rep.{w} k (PushoutI φ)}

/-! ### Gluing one-cocycles -/

/-- The affine action of `PushoutI φ` on `A` glued from the affine actions of compatible
one-cocycles on the factors and on the base. -/
private def pushoutIPerm (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) :
    PushoutI φ →* Equiv.Perm A :=
  PushoutI.lift
    (fun i ↦ affinePerm (A.ρ.comp (PushoutI.of i)) (f i) (cocycles₁_map_one _)
      (cocycles₁_map_mul (f i)))
    (affinePerm (A.ρ.comp (PushoutI.base φ)) c (cocycles₁_map_one _) (cocycles₁_map_mul c))
    fun i ↦ MonoidHom.ext fun h ↦ Equiv.ext fun v ↦ by
      rw [MonoidHom.comp_apply, affinePerm_apply, affinePerm_apply, hf,
        MonoidHom.comp_apply, MonoidHom.comp_apply, PushoutI.of_apply_eq_base]

private theorem pushoutIPerm_of (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (i : ι)
    (g : G i) (v : A) : pushoutIPerm f c hf (PushoutI.of i g : PushoutI φ) v =
      A.ρ (PushoutI.of i g : PushoutI φ) v + f i g := by
  rw [pushoutIPerm, PushoutI.lift_of, affinePerm_apply, MonoidHom.comp_apply]

private theorem pushoutIPerm_base (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (h : H)
    (v : A) : pushoutIPerm f c hf (PushoutI.base φ h) v = A.ρ (PushoutI.base φ h) v + c h := by
  rw [pushoutIPerm, PushoutI.lift_base, affinePerm_apply, MonoidHom.comp_apply]

private theorem pushoutIPerm_apply (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h)
    (x : PushoutI φ) (v : A) :
    pushoutIPerm f c hf x v = A.ρ x v + pushoutIPerm f c hf x 0 := by
  induction x using PushoutI.induction_on generalizing v with
  | of i g => rw [pushoutIPerm_of, pushoutIPerm_of, map_zero, zero_add]
  | base h => rw [pushoutIPerm_base, pushoutIPerm_base, map_zero, zero_add]
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx, hx (pushoutIPerm f c hf y 0),
      map_add, map_mul, mul_apply_eq_comp, add_assoc]

/-- **Gluing one-cocycles on an amalgamated product.** One-cocycles `f i` on the factors `G i`
and `c` on the base `H` of `PushoutI φ` which agree on `H`, `f i (φ i h) = c h`, are the
restrictions of a one-cocycle on `PushoutI φ` (`TauCeti.groupCohomology.pushoutILift_of`,
`TauCeti.groupCohomology.pushoutILift_base`), which is unique by
`TauCeti.groupCohomology.cocycles₁_ext_pushoutI`. -/
def pushoutILift (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) : cocycles₁ A :=
  ⟨fun x ↦ pushoutIPerm f c hf x 0, (mem_cocycles₁_iff _).2 fun x y ↦ by
    rw [map_mul, Equiv.Perm.mul_apply, pushoutIPerm_apply]⟩

@[simp]
theorem pushoutILift_of (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (i : ι)
    (g : G i) : pushoutILift f c hf (PushoutI.of i g) = f i g := by
  rw [pushoutILift, cocycles₁.coe_mk, pushoutIPerm_of, map_zero, zero_add]

@[simp]
theorem pushoutILift_base (f : ∀ i, cocycles₁ (res (PushoutI.of (φ := φ) i) A))
    (c : cocycles₁ (res (PushoutI.base φ) A)) (hf : ∀ i h, f i (φ i h) = c h) (h : H) :
    pushoutILift f c hf (PushoutI.base φ h) = c h := by
  rw [pushoutILift, cocycles₁.coe_mk, pushoutIPerm_base, map_zero, zero_add]

/-- A one-cocycle on `PushoutI φ` is determined by its values on the factors and on the base. -/
theorem cocycles₁_ext_pushoutI {F F' : cocycles₁ A}
    (hof : ∀ i (g : G i), F (PushoutI.of i g) = F' (PushoutI.of i g))
    (hbase : ∀ h, F (PushoutI.base φ h) = F' (PushoutI.base φ h)) : F = F' := by
  refine cocycles₁_ext fun x ↦ ?_
  induction x using PushoutI.induction_on with
  | of i g => exact hof i g
  | base h => exact hbase h
  | mul x y hx hy => rw [cocycles₁_map_mul, cocycles₁_map_mul F', hx, hy]

/-- With at least one factor, a one-cocycle on `PushoutI φ` is determined by its values on the
factors. -/
theorem cocycles₁_ext_pushoutI_nonempty [Nonempty ι] {F F' : cocycles₁ A}
    (hof : ∀ i (g : G i), F (PushoutI.of i g) = F' (PushoutI.of i g)) : F = F' :=
  cocycles₁_ext_pushoutI hof fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← PushoutI.of_apply_eq_base φ i h]
    exact hof i _

/-! ### The low-degree Mayer–Vietoris sequence -/

/-- A vector is invariant under `PushoutI φ` exactly when it is invariant under the base and under
every factor. -/
theorem mem_invariants_pushoutI_iff {v : A} :
    v ∈ A.ρ.invariants ↔ v ∈ Representation.invariants (A.ρ.comp (PushoutI.base φ)) ∧
      ∀ i, v ∈ Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i)) := by
  refine ⟨fun hv ↦ ⟨fun h ↦ hv _, fun i g ↦ hv _⟩, fun ⟨hbase, hof⟩ x ↦ ?_⟩
  induction x using PushoutI.induction_on with
  | of i g => exact hof i g
  | base h => exact hbase h
  | mul x y hx hy => rw [map_mul, mul_apply_eq_comp, hy, hx]

/-- A vector invariant under a factor `G i` is invariant under the base `H`. -/
theorem invariants_comp_of_le_invariants_comp_base (i : ι) :
    Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i)) ≤
      Representation.invariants (A.ρ.comp (PushoutI.base φ)) := fun v hv h ↦ by
  simpa [← PushoutI.of_apply_eq_base φ i h] using hv (φ i h)

variable (A)

/-- The restriction of invariants `A^G → A^H × ∏ᵢ A^(G i)` of the Mayer–Vietoris sequence of the
amalgamated product `G = PushoutI φ`. -/
def pushoutIRes₀ : A.ρ.invariants →ₗ[k] Representation.invariants (A.ρ.comp (PushoutI.base φ)) ×
    ∀ i, Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i)) :=
  (Submodule.inclusion fun _ ↦ (mem_invariants_pushoutI_iff.1 · |>.1)).prod
    (LinearMap.pi fun i ↦ Submodule.inclusion fun _ ↦ (mem_invariants_pushoutI_iff.1 · |>.2 i))

/-- The difference map `(w, a) ↦ (a i - w)ᵢ`, `A^H × ∏ᵢ A^(G i) → ∏ᵢ A^H`, of the Mayer–Vietoris
sequence of `PushoutI φ`. -/
def pushoutIDiff₀ : Representation.invariants (A.ρ.comp (PushoutI.base φ)) ×
    (∀ i, Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i))) →ₗ[k]
      ι → Representation.invariants (A.ρ.comp (PushoutI.base φ)) :=
  LinearMap.pi fun i ↦ Submodule.inclusion (invariants_comp_of_le_invariants_comp_base i) ∘ₗ
    LinearMap.proj i ∘ₗ LinearMap.snd _ _ _ - LinearMap.fst _ _ _

variable {A}

@[simp]
theorem coe_pushoutIRes₀_fst (w : A.ρ.invariants) : ((pushoutIRes₀ A w).1 : A) = w :=
  (rfl)

@[simp]
theorem coe_pushoutIRes₀_snd (w : A.ρ.invariants) (i : ι) : ((pushoutIRes₀ A w).2 i : A) = w :=
  (rfl)

@[simp]
theorem coe_pushoutIDiff₀_apply (p : Representation.invariants (A.ρ.comp (PushoutI.base φ)) ×
    ∀ i, Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i))) (i : ι) :
    (pushoutIDiff₀ A p i : A) = p.2 i - p.1 :=
  (rfl)

theorem pushoutIRes₀_injective : Function.Injective (pushoutIRes₀ A) := fun w w' h ↦
  Subtype.ext <| by simpa using congrArg (fun p ↦ (p.1 : A)) h

/-- **Exactness at `A^H × ∏ᵢ A^(G i)`.** A pair `(w, a)` has vanishing differences `a i - w`
exactly when it is the restriction of a `PushoutI φ`-invariant vector. -/
theorem exact_pushoutIRes₀_pushoutIDiff₀ : Function.Exact (pushoutIRes₀ A) (pushoutIDiff₀ A) := by
  intro p
  constructor
  · intro hp
    obtain ⟨w, a⟩ := p
    have ha (i : ι) : (a i : A) = w := by
      simpa [sub_eq_zero] using congrArg Subtype.val (congrFun hp i)
    refine ⟨⟨w, mem_invariants_pushoutI_iff.2 ⟨w.property, fun i ↦ ha i ▸ (a i).property⟩⟩, ?_⟩
    ext i <;> simp [ha]
  · rintro ⟨v, rfl⟩
    ext i
    simp

end Cocycles

section Cohomology

variable [CommRing k] {A : Rep.{u} k (PushoutI φ)}

variable (A)

/-- The coboundary `g ↦ g • v - v` on the factor `G i`, as a one-cocycle. -/
private def factorCoboundary (i : ι) (v : A) : cocycles₁ (res (PushoutI.of (φ := φ) i) A) :=
  ⟨d₀₁ (res (PushoutI.of (φ := φ) i) A) v,
    d₀₁_apply_mem_cocycles₁ (A := res (PushoutI.of (φ := φ) i) A) v⟩

private theorem factorCoboundary_apply (i : ι) (v : A) (g : G i) :
    factorCoboundary A i v g = A.ρ (PushoutI.of i g) v - v := by
  -- `simp` does not apply `cocycles₁.coe_mk` through the restriction `res`, so rewrite first.
  rw [factorCoboundary, cocycles₁.coe_mk]
  simp

/-- The one-cocycle on `PushoutI φ` attached to a family `u` of `H`-invariant vectors: on the
factor `G i` it is the coboundary `g ↦ g • u i - u i`, and it vanishes on the base. -/
def pushoutIδCocycle :
    (ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) →ₗ[k] cocycles₁ A where
  toFun u := pushoutILift (fun i ↦ factorCoboundary A i (u i)) 0 fun i h ↦ by
    simpa [factorCoboundary_apply, ← PushoutI.of_apply_eq_base φ i h, sub_eq_zero] using
      (u i).property h
  map_add' u u' := cocycles₁_ext_pushoutI
    (fun i g ↦ by simp [factorCoboundary_apply]; abel)
    (fun h ↦ by simp)
  map_smul' r u := cocycles₁_ext_pushoutI
    (fun i g ↦ by simp [factorCoboundary_apply, smul_sub])
    (fun h ↦ by simp)

variable {A} in
@[simp]
theorem pushoutIδCocycle_of (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ)))
    (i : ι) (g : G i) :
    pushoutIδCocycle A u (PushoutI.of i g) = A.ρ (PushoutI.of i g) (u i) - u i := by
  simp [pushoutIδCocycle, factorCoboundary_apply]

variable {A} in
@[simp]
theorem pushoutIδCocycle_base (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ)))
    (h : H) : pushoutIδCocycle A u (PushoutI.base φ h) = 0 := by
  simp [pushoutIδCocycle]

/-- The connecting map `∏ᵢ A^H → H¹(PushoutI φ, A)` of the Mayer–Vietoris sequence: the class of
`TauCeti.groupCohomology.pushoutIδCocycle`. -/
def pushoutIδ : (ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) →ₗ[k] H1 A :=
  (H1π A).hom ∘ₗ pushoutIδCocycle A

/-- The restriction `H¹(PushoutI φ, A) → H¹(H, A) × ∏ᵢ H¹(G i, A)` of the Mayer–Vietoris
sequence. -/
def pushoutIRes₁ : H1 A →ₗ[k] H1 (res (PushoutI.base φ) A) ×
    ∀ i, H1 (res (PushoutI.of (φ := φ) i) A) :=
  (map (PushoutI.base φ) (𝟙 _) 1).hom.prod
    (LinearMap.pi fun i ↦ (map (PushoutI.of (φ := φ) i) (𝟙 _) 1).hom)

variable {A}

theorem pushoutIδ_apply (u : ι → Representation.invariants (A.ρ.comp (PushoutI.base φ))) :
    pushoutIδ A u = H1π A (pushoutIδCocycle A u) :=
  (rfl)

theorem pushoutIRes₁_apply (x : H1 A) :
    pushoutIRes₁ A x =
      (map (PushoutI.base φ) (𝟙 _) 1 x, fun i ↦ map (PushoutI.of (φ := φ) i) (𝟙 _) 1 x) :=
  (rfl)

/-- **Exactness at `∏ᵢ A^H`.** The connecting map kills a family `u` exactly when it is a family of
differences `a i - w` of an `H`-invariant `w` and `G i`-invariant vectors `a i`. -/
theorem exact_pushoutIDiff₀_pushoutIδ : Function.Exact (pushoutIDiff₀ A) (pushoutIδ A) := by
  intro u
  rw [pushoutIδ_apply, H1π_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hw' (x : PushoutI φ) : A.ρ x w - w = pushoutIδCocycle A u x := congrFun hw x
    have hwH : w ∈ Representation.invariants (A.ρ.comp (PushoutI.base φ)) := fun h ↦ by
      simpa [sub_eq_zero] using hw' (PushoutI.base φ h)
    have ha (i : ι) : (u i : A) - w ∈ Representation.invariants (A.ρ.comp (PushoutI.of i)) :=
      fun g ↦ by
        have := hw' (PushoutI.of i g)
        simp only [pushoutIδCocycle_of] at this
        simp only [MonoidHom.comp_apply, map_sub]
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact this.symm
    exact ⟨(⟨-w, neg_mem hwH⟩, fun i ↦ ⟨u i - w, ha i⟩), funext fun i ↦ Subtype.ext (by simp)⟩
  · rintro ⟨⟨w, a⟩, rfl⟩
    have hF : pushoutIδCocycle A (pushoutIDiff₀ A (w, a)) =
        ⟨d₀₁ A (-w), d₀₁_apply_mem_cocycles₁ _⟩ := by
      refine cocycles₁_ext_pushoutI (fun i g ↦ ?_) (fun h ↦ ?_)
      · have ha : A.ρ (PushoutI.of i g) (a i) = a i := (a i).property g
        simp [ha]
      · have hw : A.ρ (PushoutI.base φ h) w = w := w.property h
        simp [hw]
    exact ⟨-w, by rw [hF, cocycles₁.coe_mk]⟩

/-- **Exactness at `H¹(PushoutI φ, A)`.** A class restricts to zero on the base and on every
factor exactly when it is in the image of the connecting map. -/
theorem exact_pushoutIδ_pushoutIRes₁ : Function.Exact (pushoutIδ A) (pushoutIRes₁ A) := by
  intro x
  simp only [pushoutIRes₁, LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, funext_iff, LinearMap.pi_apply, Pi.zero_apply]
  constructor
  · induction x using H1_induction_on with | h F => ?_
    simp only [H1π_comp_map_apply]
    rintro ⟨hb, ha⟩
    obtain ⟨b, hb⟩ := (H1π_eq_zero_iff _).1 hb
    choose a ha using fun i ↦ (H1π_eq_zero_iff _).1 (ha i)
    have hb' (h : H) : A.ρ (PushoutI.base φ h) b - b = F (PushoutI.base φ h) := congrFun hb h
    have ha' (i : ι) (g : G i) : A.ρ (PushoutI.of i g) (a i) - a i = F (PushoutI.of i g) :=
      congrFun (ha i) g
    have hu (i : ι) : a i - b ∈ Representation.invariants (A.ρ.comp (PushoutI.base φ)) :=
      fun h ↦ by
        have h1 := ha' i (φ i h)
        rw [PushoutI.of_apply_eq_base, ← hb' h] at h1
        simp only [MonoidHom.comp_apply, map_sub]
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact h1
    refine ⟨fun i ↦ ⟨a i - b, hu i⟩, ?_⟩
    rw [pushoutIδ_apply, H1π_eq_iff]
    have hF : pushoutIδCocycle A (fun i ↦ ⟨a i - b, hu i⟩) - F =
        ⟨d₀₁ A (-b), d₀₁_apply_mem_cocycles₁ _⟩ := by
      refine cocycles₁_ext_pushoutI (fun i g ↦ ?_) (fun h ↦ ?_)
      · simp [← ha' i g]
        abel
      · simp [← hb' h]
    exact ⟨-b, by rw [← cocycles₁.coe_sub, hF, cocycles₁.coe_mk]⟩
  · rintro ⟨u, rfl⟩
    simp only [pushoutIδ_apply, H1π_comp_map_apply]
    refine ⟨(H1π_eq_zero_iff _).2 ⟨0, ?_⟩, fun i ↦ (H1π_eq_zero_iff _).2 ⟨u i, ?_⟩⟩ <;>
      funext <;> rw [coe_mapCocycles₁] <;> simp

end Cohomology

section Finrank

variable [Field k] {A : Rep.{u} k (PushoutI φ)}

open Module in
/-- **The dimension of `H¹` of an amalgamated product.** Over a field, for a finite-dimensional
representation `A` of `PushoutI φ` with finitely many factors, if `H¹` of the base and of every
factor vanishes then
`dim H¹(G, A) + dim A^H + ∑ᵢ dim A^(G i) = |ι| dim A^H + dim A^G`. -/
theorem finrank_H1_pushoutI_add [Fintype ι] [Module.Finite k A]
    (hH : Subsingleton (H1 (res (PushoutI.base φ) A)))
    (hG : ∀ i, Subsingleton (H1 (res (PushoutI.of (φ := φ) i) A))) :
    finrank k (H1 A) + finrank k (Representation.invariants (A.ρ.comp (PushoutI.base φ))) +
        ∑ i, finrank k (Representation.invariants (A.ρ.comp (PushoutI.of (φ := φ) i))) =
      Fintype.card ι * finrank k (Representation.invariants (A.ρ.comp (PushoutI.base φ))) +
        finrank k A.ρ.invariants := by
  have hδ : LinearMap.range (pushoutIδ A) = ⊤ := by
    rw [← exact_pushoutIδ_pushoutIRes₁.linearMap_ker_eq, LinearMap.ker_eq_top]
    ext x
    · exact Subsingleton.elim (α := H1 (res (PushoutI.base φ) A)) _ _
    · exact Subsingleton.elim (α := H1 (res (PushoutI.of (φ := φ) _) A)) _ _
  have h₁ := LinearMap.finrank_range_add_finrank_ker (pushoutIδ A)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (pushoutIDiff₀ A)
  rw [hδ, finrank_top, exact_pushoutIDiff₀_pushoutIδ.linearMap_ker_eq] at h₁
  rw [exact_pushoutIRes₀_pushoutIDiff₀.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj pushoutIRes₀_injective, finrank_prod, finrank_pi_fintype] at h₂
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₁
  omega

end Finrank

end TauCeti.groupCohomology
