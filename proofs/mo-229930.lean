import OMAStatements.S_mo_229930
import Mathlib
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_229930.main := by
  intro V _ _ A sk pa bi db h
  have pol (d a b c e : V) : A d a b c e + A d a c b e + A b a d c e + A b a c d e + A c a d b e + A c a b d e = 0 := by
    have hh := h (d+b+c) a e
    have h1 := h (d+b) a e
    have h2 := h (d+c) a e
    have h3 := h (b+c) a e
    simp only [map_add, LinearMap.add_apply] at hh h1 h2 h3
    linarith [h d a e, h b a e, h c a e]
  intro d a b c e
  clear h
  grind (ematch := 1000) (gen := 20) (instances := 3000)
