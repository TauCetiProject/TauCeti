/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.GroupTheory.CoprimeAction.FixedPoints
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Irreducible restriction to the fixed subgroup

Let `S` act on `Γ`, and let `ρ` be a representation of `Γ ⋊ S`. If its restriction to
`C = FixedPoints.subgroup S Γ` is irreducible over an algebraically closed field, every
acting element operates by a scalar, since it commutes with `C`. Consequently the action
of `S` on `Γ` is trivial modulo the kernel of the restriction of `ρ` to `Γ`.

For finite coprime groups, with `S` or `Γ` solvable, the fixed-coset theorem then gives
`Γ = C · ker (ρ|_Γ)`. This is the kernel conclusion in the equality case of Glauberman's
restriction formula.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Corollary 5 (b), p. 1474.
-/

public section

open SemidirectProduct

namespace Representation

variable {k Γ S V : Type*} [Field k] [IsAlgClosed k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) V)
  [IsIrreducible (ρ.comp (inl.comp (FixedPoints.subgroup S Γ).subtype))]

/-- An acting element operates by a scalar if the restriction to the fixed subgroup is
irreducible. Neither finiteness nor coprimality of the groups is needed. -/
theorem exists_forall_inr_apply_eq_smul (s : S) :
    ∃ c : k, ∀ v : V, ρ (inr s) v = c • v := by
  apply IsIrreducible.exists_forall_apply_eq_smul
    (ρ := ρ.comp (inl.comp (FixedPoints.subgroup S Γ).subtype))
  intro t v
  have hcomm := (commute_inr_inl_of_mem_fixedPoints s t.property).eq
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul] using
    LinearMap.congr_fun (congrArg ρ hcomm) v

/-- If the restriction to the fixed subgroup is irreducible, the representation of `Γ`
identifies each element with all its translates under the acting group. -/
@[simp]
theorem apply_inl_smul_eq (s : S) (g : Γ) : ρ (inl (s • g)) = ρ (inl g) := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_inr_apply_eq_smul s
  have hcomm : Commute (ρ (inr s)) (ρ (inl g)) := by
    ext v
    simp [mul_apply_eq_comp, hc]
  have hconj : (inl (s • g) : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) =
      inr s * inl g * inr s⁻¹ := by
    simpa using inl_aut (φ := MulDistribMulAction.toMulAut S Γ) s g
  rw [hconj, map_mul, map_mul, hcomm.eq, mul_assoc]
  simp [← map_mul]

/-- **The fixed subgroup and the kernel generate the whole group.** For a coprime action
with either group solvable, an irreducible restriction to the fixed subgroup implies that
every element of `Γ` is a fixed element times an element of the kernel of `ρ|_Γ`. -/
theorem exists_mem_fixedPoints_subgroup_inv_mul_mem_ker
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ) (g : Γ) :
    ∃ c : FixedPoints.subgroup S Γ, (c : Γ)⁻¹ * g ∈ (ρ.comp inl).ker := by
  have hg (s : S) : g⁻¹ * (s • g) ∈ (ρ.comp inl).ker := by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul]
    simp [← map_mul]
  obtain ⟨c, hc, hgc⟩ := TauCeti.exists_mem_fixedPoints_subgroup_inv_mul_mem_of_coprime
    (hcop.symm.coprime_dvd_right (Subgroup.card_subgroup_dvd_card _))
    (hsolv.imp_right fun (_ : Group.IsSolvable Γ) => inferInstance) hg
  exact ⟨⟨c, hc⟩, by simpa using (ρ.comp inl).ker.inv_mem hgc⟩

end Representation
