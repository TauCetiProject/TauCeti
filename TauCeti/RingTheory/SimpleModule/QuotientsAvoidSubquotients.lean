/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Modules whose nonzero quotients are not subquotients of another module

For modules `M` and `N` over a ring `R`, `TauCeti.QuotientsAvoidSubquotients R M N` says that
**no nonzero quotient of `M` is isomorphic to a subquotient of `N`**.  A subquotient of `N` is a
quotient of a submodule of `N`, so the condition says: whenever a quotient `M ⧸ K` is the image of
a surjective linear map out of a submodule of `N`, the quotient is zero, that is `K = ⊤`.

This is one of the residual-image clauses of Fakhruddin–Khare–Patrikis, Assumption 4.1, in the
theory of lifting Galois representations: there `R = 𝔽_p[Γ]` is the group algebra over the prime
field of a Galois group `Γ` (a `MonoidAlgebra (ZMod p) Γ`-module being a representation of `Γ`
over `𝔽_p`), `M` is the adjoint representation of a residual representation and `N` is its
Tate-twisted dual. It makes no semisimplicity assumption, and over a larger coefficient field `k`
it is imposed on the underlying prime-field representations.

## Main definitions

* `TauCeti.QuotientsAvoidSubquotients R M N`: no nonzero quotient of `M` is a subquotient of `N`.

## Main results

* `TauCeti.QuotientsAvoidSubquotients.subsingleton_of_surjective`: under the condition, a module
  that is both a quotient of `M` and a quotient of a submodule of `N` is zero.
* `TauCeti.quotientsAvoidSubquotients_iff_forall_linearMap_eq_zero`: equivalently, every linear map
  from `M` to a subquotient of `N` vanishes; in particular `Hom_R(M, N) = 0`
  (`TauCeti.QuotientsAvoidSubquotients.linearMap_eq_zero`), so the condition fails for `M = N ≠ 0`
  (`TauCeti.not_quotientsAvoidSubquotients_self`).
* `TauCeti.QuotientsAvoidSubquotients.of_surjective_left`,
  `TauCeti.QuotientsAvoidSubquotients.of_injective_right` and
  `TauCeti.QuotientsAvoidSubquotients.of_surjective_right`: the condition passes to quotients of `M`
  and to submodules and quotients of `N`; hence it is invariant under linear equivalences
  (`TauCeti.quotientsAvoidSubquotients_congr`).
* `TauCeti.QuotientsAvoidSubquotients.prod_left` and
  `TauCeti.QuotientsAvoidSubquotients.prod_right`: the condition is closed under binary products
  on either side.
* `TauCeti.quotientsAvoidSubquotients_iff_forall_isCoatom` and
  `TauCeti.quotientsAvoidSubquotients_iff_forall_isCoatom_of_isNoetherian`: for a finitely
  generated `M`, or a Noetherian `N`, it suffices to test the *simple* quotients `M ⧸ K`, `K` a
  maximal submodule.
* `TauCeti.quotientsAvoidSubquotients_iff_forall_isCoatom_jordanHolderMultiplicity_eq_zero`: for a
  module `N` of finite length the condition says that no simple quotient of `M` is a
  Jordan–Hölder constituent of `N`.
* `TauCeti.quotientsAvoidSubquotients_of_jordanHolderMultiplicity_eq_zero`: **disjoint
  Jordan–Hölder constituents imply the condition**: if no simple module is a constituent of both
  `M` and `N`, then no nonzero quotient of `M` is a subquotient of `N`.
* `TauCeti.quotientsAvoidSubquotients_of_smul_eq_zero_of_smul_eq_self` and
  `TauCeti.quotientsAvoidSubquotients_of_smul_eq_of_isUnit_sub`: an element of `R` acting by `0` on
  `M` and by `1` on `N`, or by scalars with invertible difference on `M` and on `N`, separates
  them; for instance, for a group algebra over a field, a group element acting trivially on `M`
  and through a nontrivial character value on `N`.

## References

* Fakhruddin, Khare and Patrikis, *Lifting and automorphy of reducible mod p Galois
  representations over global fields*, Assumption 4.1 and Appendix A.
-/

public section

namespace TauCeti

universe u v v' w w'

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M] (N : Type w) [AddCommGroup N] [Module R N]

/-- **No nonzero quotient of `M` is a subquotient of `N`.**  Whenever a submodule `B` of `N` maps
onto a quotient `M ⧸ K`, that quotient is zero: `K = ⊤`.  A quotient of a submodule is a
subquotient, so this says that no nonzero quotient of `M` is isomorphic to a subquotient of `N`. -/
def QuotientsAvoidSubquotients : Prop :=
  ∀ (K : Submodule R M) (B : Submodule R N) (f : B →ₗ[R] M ⧸ K), Function.Surjective f → K = ⊤

variable {R M N}
variable {M' : Type v'} [AddCommGroup M'] [Module R M'] {N' : Type w'} [AddCommGroup N']
  [Module R N']

/-- The defining property of `TauCeti.QuotientsAvoidSubquotients`. -/
theorem quotientsAvoidSubquotients_iff :
    QuotientsAvoidSubquotients R M N ↔
      ∀ (K : Submodule R M) (B : Submodule R N) (f : B →ₗ[R] M ⧸ K),
        Function.Surjective f → K = ⊤ :=
  Iff.rfl

/-- A quotient `M ⧸ K` onto which a submodule of `N` maps is zero. -/
theorem QuotientsAvoidSubquotients.eq_top (h : QuotientsAvoidSubquotients R M N)
    {K : Submodule R M} {B : Submodule R N} (f : B →ₗ[R] M ⧸ K) (hf : Function.Surjective f) :
    K = ⊤ :=
  h K B f hf

/-- **A common quotient of `M` and of a submodule of `N` is zero.**  This is the form of
`TauCeti.QuotientsAvoidSubquotients` for an arbitrary module `W` presented both as a quotient of
`M` and as a quotient of a submodule of `N`. -/
theorem QuotientsAvoidSubquotients.subsingleton_of_surjective
    (h : QuotientsAvoidSubquotients R M N) {W : Type*} [AddCommGroup W] [Module R W]
    (g : M →ₗ[R] W) (hg : Function.Surjective g) {B : Submodule R N} (f : B →ₗ[R] W)
    (hf : Function.Surjective f) : Subsingleton W := by
  let e := g.quotKerEquivOfSurjective hg
  have hker : LinearMap.ker g = ⊤ :=
    h.eq_top (e.symm.toLinearMap ∘ₗ f) (e.symm.surjective.comp hf)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hg x
  obtain ⟨y, rfl⟩ := hg y
  rw [LinearMap.ker_eq_top.mp hker, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **Every linear map from `M` to a subquotient of `N` vanishes**, and conversely this
characterises `TauCeti.QuotientsAvoidSubquotients`.  The subquotient of `N` cut out by
submodules `A` and `B` is `Submodule.Subquotient B A`, the quotient of `B` by its elements lying
in `A`. -/
theorem quotientsAvoidSubquotients_iff_forall_linearMap_eq_zero :
    QuotientsAvoidSubquotients R M N ↔
      ∀ (A B : Submodule R N) (f : M →ₗ[R] B.Subquotient A), f = 0 := by
  constructor
  · intro h A B f
    -- The range of `f` is a quotient of `M`; it is also a quotient of the submodule of `N`
    -- consisting of the elements of `B` whose class lies in the range.
    let C : Submodule R B := (LinearMap.range f).comap (Submodule.comap B.subtype A).mkQ
    let e := Submodule.equivMapOfInjective B.subtype B.injective_subtype C
    have := h.subsingleton_of_surjective f.rangeRestrict f.surjective_rangeRestrict
      (((Submodule.comap B.subtype A).mkQ.submoduleComap (LinearMap.range f)) ∘ₗ
        e.symm.toLinearMap)
      ((LinearMap.submoduleComap_surjective_of_surjective _ _
        (Submodule.mkQ_surjective _)).comp e.symm.surjective)
    ext x
    simpa using congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 0)
  · intro h K B f hf
    -- `M ⧸ K` is the subquotient `B ⧸ ker f` of `N`, and `M → M ⧸ K` vanishes.
    let e := (f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _
      (Submodule.comap_map_eq_of_injective B.injective_subtype (LinearMap.ker f)).symm)
    have h0 := h ((LinearMap.ker f).map B.subtype) B (e.toLinearMap ∘ₗ K.mkQ)
    rw [← Submodule.ker_mkQ K, ← LinearMap.ker_comp_of_ker_eq_bot K.mkQ e.ker, h0,
      LinearMap.ker_zero]

/-- **There are no nonzero linear maps from `M` to `N`.** -/
theorem QuotientsAvoidSubquotients.linearMap_eq_zero (h : QuotientsAvoidSubquotients R M N)
    (f : M →ₗ[R] N) : f = 0 :=
  LinearMap.ker_eq_top.mp (h.eq_top f.quotKerEquivRange.symm.toLinearMap
    f.quotKerEquivRange.symm.surjective)

/-- A nonzero module is a nonzero quotient of itself, so the condition fails for `M` and `M`. -/
theorem not_quotientsAvoidSubquotients_self [Nontrivial M] :
    ¬ QuotientsAvoidSubquotients R M M := fun h ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx (by simpa using congrArg (fun φ : M →ₗ[R] M ↦ φ x) (h.linearMap_eq_zero LinearMap.id))

/-- The zero module has no nonzero quotients. -/
theorem quotientsAvoidSubquotients_of_subsingleton_left [Subsingleton M] :
    QuotientsAvoidSubquotients R M N :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- The zero module has no nonzero subquotients. -/
theorem quotientsAvoidSubquotients_of_subsingleton_right [Subsingleton N] :
    QuotientsAvoidSubquotients R M N := fun K B f hf ↦ by
  have : Subsingleton (M ⧸ K) := hf.subsingleton
  exact Submodule.Quotient.subsingleton_iff.mp this

/-- **The condition passes to quotients of `M`.** -/
theorem QuotientsAvoidSubquotients.of_surjective_left (h : QuotientsAvoidSubquotients R M N)
    (g : M →ₗ[R] M') (hg : Function.Surjective g) : QuotientsAvoidSubquotients R M' N :=
  fun K _ f hf ↦ Submodule.Quotient.subsingleton_iff.mp
    (h.subsingleton_of_surjective (K.mkQ ∘ₗ g) ((Submodule.mkQ_surjective K).comp hg) f hf)

/-- **The condition passes to submodules of `N`**, more generally to modules embedding in `N`. -/
theorem QuotientsAvoidSubquotients.of_injective_right (h : QuotientsAvoidSubquotients R M N)
    (g : N' →ₗ[R] N) (hg : Function.Injective g) : QuotientsAvoidSubquotients R M N' :=
  fun _ B f hf ↦ h.eq_top (f ∘ₗ (Submodule.equivMapOfInjective g hg B).symm.toLinearMap)
    (hf.comp (LinearEquiv.surjective _))

/-- **The condition passes to quotients of `N`**: a subquotient of a quotient of `N` is a
subquotient of `N`. -/
theorem QuotientsAvoidSubquotients.of_surjective_right (h : QuotientsAvoidSubquotients R M N)
    (g : N →ₗ[R] N') (hg : Function.Surjective g) : QuotientsAvoidSubquotients R M N' :=
  fun _ B f hf ↦ h.eq_top (f ∘ₗ g.submoduleComap B)
    (hf.comp (LinearMap.submoduleComap_surjective_of_surjective g B hg))

/-- The condition depends on `M` and `N` only up to linear equivalence. -/
theorem quotientsAvoidSubquotients_congr (e : M ≃ₗ[R] M') (e' : N ≃ₗ[R] N') :
    QuotientsAvoidSubquotients R M N ↔ QuotientsAvoidSubquotients R M' N' :=
  ⟨fun h ↦ (h.of_surjective_left e.toLinearMap e.surjective).of_surjective_right
      e'.toLinearMap e'.surjective,
    fun h ↦ (h.of_surjective_left e.symm.toLinearMap e.symm.surjective).of_surjective_right
      e'.symm.toLinearMap e'.symm.surjective⟩

/-- **The condition is closed under products of the quotient side**: if no nonzero quotient of `M`
and none of `M'` is a subquotient of `N`, then no nonzero quotient of `M × M'` is. -/
theorem QuotientsAvoidSubquotients.prod_left (h : QuotientsAvoidSubquotients R M N)
    (h' : QuotientsAvoidSubquotients R M' N) : QuotientsAvoidSubquotients R (M × M') N := by
  intro K B f hf
  -- The image `I` of `M` in `(M × M') ⧸ K` has cokernel a common quotient of `M'` and of `B`.
  let I := LinearMap.range (K.mkQ ∘ₗ LinearMap.inl R M M')
  have hI : I = ⊤ := by
    refine Submodule.Quotient.subsingleton_iff.mp (h'.subsingleton_of_surjective
      (I.mkQ ∘ₗ K.mkQ ∘ₗ LinearMap.inr R M M') (fun z ↦ ?_) (I.mkQ ∘ₗ f)
      ((Submodule.mkQ_surjective I).comp hf))
    obtain ⟨⟨m, m'⟩, rfl⟩ := ((Submodule.mkQ_surjective I).comp K.mkQ_surjective) z
    refine ⟨m', (Submodule.Quotient.eq I).mpr ⟨-m, ?_⟩⟩
    simp [← Submodule.Quotient.mk_sub]
  exact Submodule.Quotient.subsingleton_iff.mp
    (h.subsingleton_of_surjective _ (LinearMap.range_eq_top.mp hI) f hf)

/-- **The condition is closed under products of the subquotient side**: if no nonzero quotient of
`M` is a subquotient of `N` or of `N'`, then none is a subquotient of `N × N'`. -/
theorem QuotientsAvoidSubquotients.prod_right (h : QuotientsAvoidSubquotients R M N)
    (h' : QuotientsAvoidSubquotients R M N') : QuotientsAvoidSubquotients R M (N × N') := by
  intro K B f hf
  -- `B₀`, the elements of `B` lying in `N × 0`, embeds in `N`, and `B ⧸ B₀` embeds in `N'`.
  let φ : B →ₗ[R] N' := LinearMap.snd R N N' ∘ₗ B.subtype
  let I := (LinearMap.ker φ).map f
  have h'' : QuotientsAvoidSubquotients R M (B ⧸ LinearMap.ker φ) :=
    h'.of_injective_right ((LinearMap.range φ).subtype ∘ₗ φ.quotKerEquivRange.toLinearMap)
      ((LinearMap.range φ).injective_subtype.comp φ.quotKerEquivRange.injective)
  -- The cokernel of `B₀ → M ⧸ K` is a common quotient of `M` and of `B ⧸ B₀`, hence zero.
  have hI : I = ⊤ := by
    refine Submodule.Quotient.subsingleton_iff.mp (h''.subsingleton_of_surjective
      (I.mkQ ∘ₗ K.mkQ) ((Submodule.mkQ_surjective I).comp K.mkQ_surjective) (B := ⊤)
      ((LinearMap.ker φ).mapQ I f (Submodule.le_comap_map _ _) ∘ₗ
        Submodule.topEquiv.toLinearMap) (fun z ↦ ?_))
    obtain ⟨b, rfl⟩ := ((Submodule.mkQ_surjective I).comp hf) z
    exact ⟨⟨Submodule.Quotient.mk b, Submodule.mem_top⟩, rfl⟩
  have h₀ : QuotientsAvoidSubquotients R M (LinearMap.ker φ) :=
    h.of_injective_right (LinearMap.fst R N N' ∘ₗ B.subtype ∘ₗ (LinearMap.ker φ).subtype)
      fun x y hxy ↦ Subtype.ext <| Subtype.ext <| Prod.ext hxy <|
        (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
  refine h₀.eq_top (B := ⊤) (f ∘ₗ (LinearMap.ker φ).subtype ∘ₗ Submodule.topEquiv.toLinearMap)
    fun z ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (hI ▸ Submodule.mem_top : z ∈ I)
  exact ⟨⟨⟨x, hx⟩, Submodule.mem_top⟩, rfl⟩

/-- A proper submodule `K` with finitely generated quotient `M ⧸ K` lies under a maximal
submodule, so the test against simple quotients `M ⧸ K'` catches `M ⧸ K`. -/
private theorem eq_top_of_forall_isCoatom
    (h : ∀ K : Submodule R M, IsCoatom K →
      ∀ (B : Submodule R N) (f : B →ₗ[R] M ⧸ K), ¬ Function.Surjective f)
    {K : Submodule R M} [Module.Finite R (M ⧸ K)] {B : Submodule R N} (f : B →ₗ[R] M ⧸ K)
    (hf : Function.Surjective f) : K = ⊤ := by
  by_contra hK
  have : Nontrivial (M ⧸ K) :=
    not_subsingleton_iff_nontrivial.mp (mt Submodule.Quotient.subsingleton_iff.mp hK)
  obtain ⟨X, hX, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R (M ⧸ K))).resolve_left
    bot_ne_top
  have hKX : K ≤ X.comap K.mkQ := fun x hx ↦ by
    simp [(Submodule.Quotient.mk_eq_zero K).mpr hx]
  exact h _ ((Submodule.isCoatom_comap_iff K.mkQ_surjective).mpr hX) B
    (Submodule.factor hKX ∘ₗ f) ((Submodule.factor_surjective hKX).comp hf)

/-- **For finitely generated `M` it suffices to test simple quotients**: no nonzero quotient of `M`
is a subquotient of `N` exactly when no quotient `M ⧸ K` by a maximal submodule `K` is. -/
theorem quotientsAvoidSubquotients_iff_forall_isCoatom [Module.Finite R M] :
    QuotientsAvoidSubquotients R M N ↔
      ∀ K : Submodule R M, IsCoatom K →
        ∀ (B : Submodule R N) (f : B →ₗ[R] M ⧸ K), ¬ Function.Surjective f :=
  ⟨fun h _ hK _ f hf ↦ hK.ne_top (h.eq_top f hf), fun h _ _ f hf ↦ eq_top_of_forall_isCoatom h f hf⟩

/-- **For Noetherian `N` it suffices to test simple quotients**: no nonzero quotient of `M` is a
subquotient of `N` exactly when no quotient `M ⧸ K` by a maximal submodule `K` is. -/
theorem quotientsAvoidSubquotients_iff_forall_isCoatom_of_isNoetherian [IsNoetherian R N] :
    QuotientsAvoidSubquotients R M N ↔
      ∀ K : Submodule R M, IsCoatom K →
        ∀ (B : Submodule R N) (f : B →ₗ[R] M ⧸ K), ¬ Function.Surjective f :=
  ⟨fun h _ hK _ f hf ↦ hK.ne_top (h.eq_top f hf), fun h _ _ f hf ↦
    have := Module.Finite.of_surjective f hf
    eq_top_of_forall_isCoatom h f hf⟩

/-- **For `N` of finite length, the condition says that no simple quotient of `M` is a
Jordan–Hölder constituent of `N`.** -/
theorem quotientsAvoidSubquotients_iff_forall_isCoatom_jordanHolderMultiplicity_eq_zero
    [IsNoetherian R N] [IsArtinian R N] :
    QuotientsAvoidSubquotients R M N ↔
      ∀ K : Submodule R M, IsCoatom K → jordanHolderMultiplicity R N (M ⧸ K) = 0 := by
  rw [quotientsAvoidSubquotients_iff_forall_isCoatom_of_isNoetherian]
  refine forall₂_congr fun K hK ↦ ?_
  have := isSimpleModule_iff_isCoatom.mpr hK
  rw [← not_iff_not, ← ne_eq, jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule]
  simp only [not_forall, not_not]

/-- **Disjoint Jordan–Hölder constituents imply the condition.**  If `M` and `N` have finite length
and no simple module is a constituent of both, then no nonzero quotient of `M` is a subquotient
of `N`.  The converse does not hold in general, since the condition only constrains the simple
quotients of `M`. -/
theorem quotientsAvoidSubquotients_of_jordanHolderMultiplicity_eq_zero [IsNoetherian R M]
    [IsArtinian R M] [IsNoetherian R N] [IsArtinian R N]
    (h : ∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      jordanHolderMultiplicity R M S ≠ 0 → jordanHolderMultiplicity R N S = 0) :
    QuotientsAvoidSubquotients R M N := by
  refine quotientsAvoidSubquotients_iff_forall_isCoatom_jordanHolderMultiplicity_eq_zero.mpr
    fun K hK ↦ ?_
  have := isSimpleModule_iff_isCoatom.mpr hK
  refine h (M ⧸ K) ?_
  rw [jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule]
  exact ⟨⊤, K.mkQ ∘ₗ (⊤ : Submodule R M).subtype, fun x ↦
    let ⟨m, hm⟩ := K.mkQ_surjective x; ⟨⟨m, Submodule.mem_top⟩, hm⟩⟩

/-- **A separating scalar.**  If some `r : R` kills `M` and acts as the identity on `N`, then no
nonzero quotient of `M` is a subquotient of `N`.  See
`TauCeti.quotientsAvoidSubquotients_of_smul_eq_of_isUnit_sub` for an element acting on `M` and
`N` by scalars with invertible difference. -/
theorem quotientsAvoidSubquotients_of_smul_eq_zero_of_smul_eq_self (r : R)
    (hM : ∀ m : M, r • m = 0) (hN : ∀ n : N, r • n = n) : QuotientsAvoidSubquotients R M N :=
  fun K B f hf ↦ Submodule.Quotient.subsingleton_iff.mp ⟨fun x y ↦ by
    have key (z : M ⧸ K) : z = 0 := by
      obtain ⟨b, rfl⟩ := hf z
      obtain ⟨m, hm⟩ := K.mkQ_surjective (f b)
      have hb : r • b = b := Subtype.ext (by rw [Submodule.coe_smul, hN])
      rw [← hb, map_smul, ← hm, ← map_smul, hM, map_zero]
    rw [key x, key y]⟩

/-- **Separating eigenvalues.**  If `z : R` acts on `M` by the scalar `μ` and on `N` by a scalar
`ν` of a ring `k` with `ν - μ` a unit, then no nonzero quotient of `M` is a subquotient of `N`.
Over a field this asks for `μ ≠ ν`; for a group algebra `R = k[Γ]` over a field `k` it applies to
a group element acting trivially on `M` and through a character value `ν ≠ 1` on `N`. -/
theorem quotientsAvoidSubquotients_of_smul_eq_of_isUnit_sub {k : Type*} [Ring k] [SMul k R]
    [Module k M] [IsScalarTower k R M] [Module k N] [IsScalarTower k R N] {z : R} {μ ν : k}
    (hM : ∀ m : M, z • m = μ • m) (hN : ∀ n : N, z • n = ν • n) (hu : IsUnit (ν - μ)) :
    QuotientsAvoidSubquotients R M N := by
  refine quotientsAvoidSubquotients_of_smul_eq_zero_of_smul_eq_self
    ((↑hu.unit⁻¹ : k) • (z - μ • 1)) (fun m ↦ ?_) (fun n ↦ ?_)
  · rw [smul_assoc, sub_smul, hM, smul_assoc, one_smul, sub_self, smul_zero]
  · rw [smul_assoc, sub_smul, hN, smul_assoc, one_smul, ← sub_smul, smul_smul, hu.val_inv_mul,
      one_smul]

/-- A nondegenerate example: over `ℤ`, no nonzero quotient of `ℤ/2` is a subquotient of `ℤ/3`,
as `4` kills `ℤ/2` and acts as the identity on `ℤ/3`. -/
example : QuotientsAvoidSubquotients ℤ (ZMod 2) (ZMod 3) :=
  quotientsAvoidSubquotients_of_smul_eq_zero_of_smul_eq_self 4 (by decide) (by decide)

end TauCeti
