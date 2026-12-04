import OMAStatements.S_mo_439600
import Mathlib

private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)
private def a : M := !![1,0;0,2]
private def b : M := !![0,1;1,0]
private def A : Mˣ := ⟨a,a,by decide,by decide⟩
private def B : Mˣ := ⟨b,b,by decide,by decide⟩
private lemma calcDet (g : M) (ha : a*g = g*a) (hb : b*g = g*b) (hn : g.det ≠ 0) : g.det = 1 := by
  have h : ∀ x y z w : ZMod 3, let m : M := !![x,y;z,w]; a*m=m*a → b*m=m*b → m.det ≠ 0 → m.det=1 := by decide
  have he : (!![g 0 0,g 0 1;g 1 0,g 1 1] : M) = g := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← he]
  apply h
  · simpa [he] using ha
  · simpa [he] using hb
  · simpa [he] using hn

theorem OMA.solution : type_of% @OMA.S_mo_439600.main := by
  let d : Mˣ →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
  have hc : Subgroup.center Mˣ ≤ d.ker := by
    intro g hg
    apply Units.ext
    apply calcDet
    · exact congrArg Units.val (Subgroup.mem_center_iff.mp hg A)
    · exact congrArg Units.val (Subgroup.mem_center_iff.mp hg B)
    · exact (d g).ne_zero
  let q := QuotientGroup.lift _ d hc
  intro he
  have hk := Abelianization.commutator_subset_ker q
  rw [he] at hk
  have hh : QuotientGroup.mk' _ A ∈ q.ker := hk trivial
  have hh' : a.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hh)
  exact (by decide : a.det ≠ 1) hh'
