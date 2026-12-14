import Target
import OwingsAdmissible
import OwingsReduction

theorem wishpool_solution : wishpool_target_prop :=
  Owings.owings_set_sum_of_even_progression_sumsets Owings.sumset_of_even_progression_blocks
