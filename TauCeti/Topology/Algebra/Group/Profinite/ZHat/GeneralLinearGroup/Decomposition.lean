/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.GeneralLinearGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The product decomposition of `GL ι ℤ̂`

The decomposition `ℤ̂ ≃+* ∏_ℓ ℤ_ℓ` of the profinite integers into their `ℓ`-adic components
(`TauCeti.zHat.ringEquivPiPadicInt`) applies entrywise to invertible matrices and gives an
isomorphism of topological groups `GL ι ℤ̂ ≃ₜ* ∏_ℓ GL ι ℤ_ℓ`, the product over all primes `ℓ`.
Its coordinates are the `ℓ`-adic projections `pr_ℓ := GeneralLinearGroup.map (zHat.component ℓ)`.

This is how statements about `GL₂(ℤ̂)` are reduced to statements about the groups `GL₂(ℤ_ℓ)`, one
prime at a time: an element is determined by its projections and every family of `ℓ`-adic
matrices occurs, so a factorisation made in every `GL₂(ℤ_ℓ)` at once (for instance a bounded
product of commutators) is a factorisation in `GL₂(ℤ̂)`. The file records how the decomposition
interacts with the structure already present on `GL ι ℤ̂`.

* **Reductions.** Reduction modulo `ℓ ^ k` factors through `pr_ℓ` and `PadicInt.toZModPow k`.
  Consequently the principal congruence subgroup `Γ(n)` corresponds to the product of the
  `ℓ`-adic congruence subgroups of level `ℓ ^ v_ℓ(n)`, the kernels of reduction modulo
  `ℓ ^ v_ℓ(n)` on `GL ι ℤ_ℓ`; at the primes not dividing `n` the factor is all of `GL ι ℤ_ℓ`.
* **Projections of subgroups.** Each `pr_ℓ` is a surjective open map. If a subgroup `H` of
  `GL ι ℤ̂` contains `Γ(N)`, then its projection `pr_ℓ H` contains the `ℓ`-adic congruence
  subgroup of level `ℓ ^ v_ℓ(N)`; in particular `pr_ℓ H = GL ι ℤ_ℓ` for every prime `ℓ ∤ N`.
* **Determinant.** The determinant is computed componentwise through the unit-group
  decomposition `TauCeti.zHat.unitsEquivPiPadicInt`, so the kernel of the determinant (the group
  `SL₂(ℤ̂)` for `ι = Fin 2`) corresponds to the product of the kernels of the `ℓ`-adic
  determinants.

## Main definitions

* `TauCeti.zHat.generalLinearGroupEquivPiPadicInt ι`: the isomorphism of topological groups
  `GL ι ℤ̂ ≃ₜ* ∀ ℓ : Nat.Primes, GL ι ℤ_[ℓ]`.

## Main results

* `TauCeti.zHat.generalLinearGroupEquivPiPadicInt_apply`: its coordinates are the projections
  `GeneralLinearGroup.map (zHat.component ℓ)`.
* `TauCeti.zHat.ext_of_generalLinearGroupMap_component`: an element of `GL ι ℤ̂` is determined by
  its `ℓ`-adic projections.
* `TauCeti.zHat.generalLinearGroupMap_component_surjective`,
  `TauCeti.zHat.isOpenMap_generalLinearGroupMap_component`: the projections are surjective and
  open.
* `TauCeti.zHat.generalLinearGroupMap_toZModPow_generalLinearGroupMap_component`: reduction
  modulo `ℓ ^ k` factors through the `ℓ`-adic projection.
* `TauCeti.zHat.mem_congruenceSubgroup_iff_forall_component`,
  `TauCeti.zHat.map_congruenceSubgroup_generalLinearGroupMap_component`: `Γ(n)` is the product of
  the `ℓ`-adic congruence subgroups of level `ℓ ^ v_ℓ(n)`.
* `TauCeti.zHat.ker_generalLinearGroupMap_toZModPow_le_map_generalLinearGroupMap_component`,
  `TauCeti.zHat.map_generalLinearGroupMap_component_eq_top_of_not_dvd`: the projections of a
  subgroup containing `Γ(N)`.
* `TauCeti.zHat.det_eq_one_iff_forall_component`, `TauCeti.zHat.ker_det_eq_comap_pi`: the kernel
  of the determinant is the product of the kernels of the `ℓ`-adic determinants.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §§1 and 5.5, where `GL₂(ℤ̂) = ∏_ℓ GL₂(ℤ_ℓ)` is used to reduce
  questions about the adelic representation to the `ℓ`-adic ones.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.3.
-/

public section

namespace TauCeti

namespace zHat

universe u

open Matrix

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The decomposition -/

/-- **The product decomposition of `GL ι ℤ̂`.** Applying the decomposition
`zHat.ringEquivPiPadicInt : ℤ̂ ≃+* ∏_ℓ ℤ_ℓ` entrywise identifies `GL ι ℤ̂` with the product of
the groups `GL ι ℤ_[ℓ]` over all primes `ℓ`, as topological groups. It is the general splitting
`Matrix.GeneralLinearGroup.piContinuousMulEquiv` along the homeomorphism `ringEquivPiPadicInt`.
Its `ℓ`-th coordinate is the `ℓ`-adic projection `GeneralLinearGroup.map (zHat.component ℓ)`
(`zHat.generalLinearGroupEquivPiPadicInt_apply`). -/
noncomputable def generalLinearGroupEquivPiPadicInt :
    GL ι (Additive zHat.{u}) ≃ₜ* ∀ ℓ : Nat.Primes, GL ι ℤ_[ℓ] :=
  GeneralLinearGroup.piContinuousMulEquiv (K := ℤ)
    { ringEquivPiPadicInt.{u}.toIntAlgEquiv with
      continuous_toFun := continuous_ringEquivPiPadicInt
      continuous_invFun := continuous_ringEquivPiPadicInt_symm }

/-- The `ℓ`-th coordinate of the product decomposition is the `ℓ`-adic projection. -/
@[simp]
theorem generalLinearGroupEquivPiPadicInt_apply (g : GL ι (Additive zHat.{u})) (ℓ : Nat.Primes) :
    generalLinearGroupEquivPiPadicInt ι g ℓ = GeneralLinearGroup.map (component ℓ) g := by
  rw [generalLinearGroupEquivPiPadicInt, GeneralLinearGroup.piContinuousMulEquiv_apply]
  exact congrArg (GeneralLinearGroup.map · g) (RingHom.ext fun a ↦ ringEquivPiPadicInt_apply a ℓ)

/-- The `ℓ`-adic projection of the element with prescribed projections is the prescribed one. -/
@[simp]
theorem generalLinearGroupMap_component_generalLinearGroupEquivPiPadicInt_symm
    (x : ∀ ℓ : Nat.Primes, GL ι ℤ_[ℓ]) (ℓ : Nat.Primes) :
    GeneralLinearGroup.map (component ℓ) ((generalLinearGroupEquivPiPadicInt.{u} ι).symm x) =
      x ℓ := by
  rw [← generalLinearGroupEquivPiPadicInt_apply, ContinuousMulEquiv.apply_symm_apply]

variable {ι}

/-- **An element of `GL ι ℤ̂` is determined by its `ℓ`-adic projections.** -/
theorem ext_of_generalLinearGroupMap_component {g h : GL ι (Additive zHat.{u})}
    (H : ∀ ℓ : Nat.Primes,
      GeneralLinearGroup.map (component ℓ) g = GeneralLinearGroup.map (component ℓ) h) :
    g = h :=
  (generalLinearGroupEquivPiPadicInt ι).injective <| funext fun ℓ ↦ by
    simp only [generalLinearGroupEquivPiPadicInt_apply, H ℓ]

/-- Two elements of `GL ι ℤ̂` are equal exactly when all their `ℓ`-adic projections agree. -/
theorem ext_iff_generalLinearGroupMap_component {g h : GL ι (Additive zHat.{u})} :
    g = h ↔ ∀ ℓ : Nat.Primes,
      GeneralLinearGroup.map (component ℓ) g = GeneralLinearGroup.map (component ℓ) h :=
  ⟨fun H _ ↦ H ▸ rfl, ext_of_generalLinearGroupMap_component⟩

variable (ι)

/-! ### The `ℓ`-adic projections -/

section Projection

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic projection, for `ℓ` given as a natural number, is the `ℓ`-th coordinate of the
product decomposition. -/
private theorem generalLinearGroupMap_component_eq_eval_comp :
    ⇑(GeneralLinearGroup.map (n := ι) (component.{u} ℓ)) =
      Function.eval (⟨ℓ, Fact.out⟩ : Nat.Primes) ∘ generalLinearGroupEquivPiPadicInt.{u} ι :=
  funext fun g ↦ (generalLinearGroupEquivPiPadicInt_apply ι g ⟨ℓ, Fact.out⟩).symm

/-- **The `ℓ`-adic projections are surjective:** every invertible `ℓ`-adic matrix is the
projection of an element of `GL ι ℤ̂`. -/
theorem generalLinearGroupMap_component_surjective :
    Function.Surjective (GeneralLinearGroup.map (n := ι) (component.{u} ℓ)) := by
  rw [generalLinearGroupMap_component_eq_eval_comp]
  exact (Function.surjective_eval _).comp (generalLinearGroupEquivPiPadicInt.{u} ι).surjective

/-- **The `ℓ`-adic projections are open maps,** as coordinate projections of a product read
through a homeomorphism. In particular the projection of an open subgroup is open. -/
theorem isOpenMap_generalLinearGroupMap_component :
    IsOpenMap (GeneralLinearGroup.map (n := ι) (component.{u} ℓ)) := by
  rw [generalLinearGroupMap_component_eq_eval_comp]
  exact (isOpenMap_eval _).comp (generalLinearGroupEquivPiPadicInt.{u} ι).toHomeomorph.isOpenMap

/-- **Reduction modulo `ℓ ^ k` factors through the `ℓ`-adic projection:** reducing the projection
modulo `ℓ ^ k` is reducing modulo `ℓ ^ k`. -/
@[simp]
theorem generalLinearGroupMap_toZModPow_generalLinearGroupMap_component (k : ℕ)
    (g : GL ι (Additive zHat.{u})) :
    GeneralLinearGroup.map (PadicInt.toZModPow k) (GeneralLinearGroup.map (component ℓ) g) =
      GeneralLinearGroup.map (toZMod ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k⟩) g := by
  ext i j
  rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
    toZModPow_component]

end Projection

/-! ### Principal congruence subgroups -/

variable {ι} in
/-- **`Γ(n)` is the product of `ℓ`-adic congruence subgroups.** An element of `GL ι ℤ̂` is the
identity modulo `n` exactly when, for every prime `ℓ`, its `ℓ`-adic projection is the identity
modulo `ℓ ^ v_ℓ(n)`. For `ℓ ∤ n` the condition is empty, since `v_ℓ(n) = 0`. -/
theorem mem_congruenceSubgroup_iff_forall_component {n : ℕ+} {g : GL ι (Additive zHat.{u})} :
    g ∈ congruenceSubgroup ι n ↔ ∀ ℓ : Nat.Primes,
      GeneralLinearGroup.map (PadicInt.toZModPow ((n : ℕ).factorization ℓ))
        (GeneralLinearGroup.map (component ℓ) g) = 1 := by
  rw [mem_congruenceSubgroup]
  refine ⟨fun hg ℓ ↦ ?_, fun hg ↦ ?_⟩
  · -- Reduction modulo `ℓ ^ v_ℓ(n)` factors through reduction modulo `n`.
    rw [generalLinearGroupMap_toZModPow_generalLinearGroupMap_component,
      ← generalLinearGroupMap_castHom_generalLinearGroupMap_toZMod ι
        (m := ⟨_, pow_pos ℓ.property.pos ((n : ℕ).factorization ℓ)⟩) (Nat.ordProj_dvd n ℓ), hg,
      map_one]
    -- The reduction lands in `GL ι (ZMod ↑⟨ℓ ^ v, _⟩)`, which unfolding the `ℕ+` coercion
    -- identifies with `GL ι (ZMod (ℓ ^ v))`.
    rfl
  · -- A residue modulo `n` is determined by its reductions modulo the prime powers `p ^ k` dividing
    -- `n`, and these factor through the reductions of the `p`-adic projection modulo `p ^ v_p(n)`.
    refine Units.ext <| Matrix.ext fun i j ↦ ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd
      fun p k hp _ hpk ↦ ?_
    have := Fact.mk hp
    have hk : k ≤ (n : ℕ).factorization p := (hp.pow_dvd_iff_le_factorization n.ne_zero).mp hpk
    -- Reducing `hg` at `p` further modulo `p ^ k` gives the reduction of `g` modulo `p ^ k`.
    have h := congrArg (GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))))
      (hg ⟨p, hp⟩)
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
      PadicInt.zmod_cast_comp_toZModPow _ _ hk, map_one] at h
    replace h := congrArg (fun x : GL ι (ZMod (p ^ k)) ↦ (x : Matrix ι ι (ZMod (p ^ k))) i j) h
    -- Compare the entries once: both sides are the reductions modulo `p ^ k`.
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply] at h
    rw [GeneralLinearGroup.map_apply, cast_toZMod_eq_toZModPow_component n hpk, h,
      ← ZMod.castHom_apply (h := hpk) (R := ZMod (p ^ k)), ← GeneralLinearGroup.map_apply, map_one]

/-- **`Γ(n)` is the product of `ℓ`-adic congruence subgroups,** as subgroups: under the product
decomposition `GL ι ℤ̂ ≃ ∏_ℓ GL ι ℤ_ℓ` it corresponds to the product over all primes `ℓ` of the
kernels of reduction modulo `ℓ ^ v_ℓ(n)`. -/
theorem congruenceSubgroup_eq_comap_pi (n : ℕ+) :
    (congruenceSubgroup.{u} ι n).toSubgroup =
      (Subgroup.pi Set.univ fun ℓ : Nat.Primes ↦
        (GeneralLinearGroup.map (n := ι) (PadicInt.toZModPow ((n : ℕ).factorization ℓ))).ker).comap
        (generalLinearGroupEquivPiPadicInt.{u} ι :
          GL ι (Additive zHat.{u}) →* ∀ ℓ : Nat.Primes, GL ι ℤ_[ℓ]) :=
  Subgroup.ext fun g ↦ mem_congruenceSubgroup_iff_forall_component.trans <| by
    simp only [Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, true_implies, MonoidHom.mem_ker,
      MonoidHom.coe_ofClass, generalLinearGroupEquivPiPadicInt_apply]

/-- **The `ℓ`-adic projection of `Γ(n)`** is the `ℓ`-adic congruence subgroup of level
`ℓ ^ v_ℓ(n)`, the kernel of reduction modulo `ℓ ^ v_ℓ(n)`. -/
theorem map_congruenceSubgroup_generalLinearGroupMap_component (n : ℕ+) (ℓ : ℕ) [Fact ℓ.Prime] :
    (congruenceSubgroup.{u} ι n).toSubgroup.map (GeneralLinearGroup.map (component ℓ)) =
      (GeneralLinearGroup.map (n := ι)
        (PadicInt.toZModPow (p := ℓ) ((n : ℕ).factorization ℓ))).ker := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact mem_congruenceSubgroup_iff_forall_component.mp hg ⟨ℓ, Fact.out⟩
  -- The element with `ℓ`-adic projection `x` and all other projections `1` lies in `Γ(n)`.
  set q : Nat.Primes := ⟨ℓ, Fact.out⟩
  refine ⟨(generalLinearGroupEquivPiPadicInt.{u} ι).symm (Pi.mulSingle q x), ?_, ?_⟩
  · refine mem_congruenceSubgroup_iff_forall_component.mpr fun p ↦ ?_
    rw [generalLinearGroupMap_component_generalLinearGroupEquivPiPadicInt_symm]
    rcases eq_or_ne p q with rfl | hp
    · rw [Pi.mulSingle_eq_same]
      exact hx
    · rw [Pi.mulSingle_eq_of_ne hp, map_one]
  · rw [generalLinearGroupMap_component_generalLinearGroupEquivPiPadicInt_symm ι _ q]
    exact Pi.mulSingle_eq_same _ _

/-! ### Projections of subgroups -/

variable {ι}

/-- **The projections of a subgroup containing `Γ(N)`.** If a subgroup `H` of `GL ι ℤ̂` contains
`Γ(N)`, its `ℓ`-adic projection contains the `ℓ`-adic congruence subgroup of level `ℓ ^ v_ℓ(N)`.
Applied with `N` the level of an open subgroup, it says that the `ℓ`-adic projection contains the
kernel of reduction modulo `ℓ ^ v_ℓ(N)`. -/
theorem ker_generalLinearGroupMap_toZModPow_le_map_generalLinearGroupMap_component
    {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (hN : (congruenceSubgroup ι N).toSubgroup ≤ H) (ℓ : ℕ) [Fact ℓ.Prime] :
    (GeneralLinearGroup.map (n := ι)
        (PadicInt.toZModPow (p := ℓ) ((N : ℕ).factorization ℓ))).ker ≤
      H.map (GeneralLinearGroup.map (component ℓ)) :=
  (map_congruenceSubgroup_generalLinearGroupMap_component ι N ℓ).ge.trans (Subgroup.map_mono hN)

/-- **A subgroup containing `Γ(N)` projects onto `GL ι ℤ_ℓ` for every prime `ℓ ∤ N`.** -/
theorem map_generalLinearGroupMap_component_eq_top_of_not_dvd
    {H : Subgroup (GL ι (Additive zHat.{u}))} {N : ℕ+}
    (hN : (congruenceSubgroup ι N).toSubgroup ≤ H) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) :
    H.map (GeneralLinearGroup.map (component ℓ)) = ⊤ := by
  refine top_le_iff.mp (le_trans (fun x _ ↦ ?_)
    (ker_generalLinearGroupMap_toZModPow_le_map_generalLinearGroupMap_component hN ℓ))
  -- At `v_ℓ(N) = 0` the reduction lands in `GL ι (ZMod 1)`, which is trivial.
  have : Subsingleton (ZMod (ℓ ^ (N : ℕ).factorization ℓ)) := by
    rw [Nat.factorization_eq_zero_of_not_dvd hℓ, pow_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-! ### The determinant -/

/-- An element of `GL ι ℤ̂` has determinant one exactly when each of its `ℓ`-adic projections
does. -/
theorem det_eq_one_iff_forall_component {g : GL ι (Additive zHat.{u})} :
    GeneralLinearGroup.det g = 1 ↔
      ∀ ℓ : Nat.Primes, GeneralLinearGroup.det (GeneralLinearGroup.map (component ℓ) g) = 1 := by
  -- Read the determinant through the unit-group decomposition `ℤ̂ˣ ≃ ∏_ℓ ℤ_ℓˣ`.
  rw [← unitsEquivPiPadicInt.injective.eq_iff, map_one, funext_iff]
  simp only [unitsEquivPiPadicInt_apply, GeneralLinearGroup.map_det, Pi.one_apply]

variable (ι) in
/-- **The kernel of the determinant is the product of the `ℓ`-adic kernels:** for `ι = Fin 2`,
`SL₂(ℤ̂) = ∏_ℓ SL₂(ℤ_ℓ)` inside `GL₂(ℤ̂) = ∏_ℓ GL₂(ℤ_ℓ)`. -/
theorem ker_det_eq_comap_pi :
    (GeneralLinearGroup.det : GL ι (Additive zHat.{u}) →* _).ker =
      (Subgroup.pi Set.univ fun ℓ : Nat.Primes ↦
        (GeneralLinearGroup.det : GL ι ℤ_[ℓ] →* _).ker).comap
        (generalLinearGroupEquivPiPadicInt.{u} ι :
          GL ι (Additive zHat.{u}) →* ∀ ℓ : Nat.Primes, GL ι ℤ_[ℓ]) := by
  ext g
  simp only [MonoidHom.mem_ker, det_eq_one_iff_forall_component, Subgroup.mem_comap,
    Subgroup.mem_pi, Set.mem_univ, true_implies, MonoidHom.coe_ofClass,
    generalLinearGroupEquivPiPadicInt_apply]

end zHat

end TauCeti
