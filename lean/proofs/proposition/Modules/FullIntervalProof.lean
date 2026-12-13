import FullIntervalData
import periods.Period9
import periods.Period10
import periods.Period11
import periods.Period12
import periods.Period13
import periods.Period14
import periods.Period15
import periods.Period16
import periods.Period17
import periods.Period18
import periods.Period19
import periods.Period20
import periods.Period21
import periods.Period22
import periods.Period23
import periods.Period24
import periods.Period25
import periods.Period26
import periods.Period27
import periods.Period28
import periods.Period29
import periods.Period30
import periods.Period31
import periods.Period32
import periods.Period33
import periods.Period34
import periods.Period35
import periods.Period36
import periods.Period37
import periods.Period38
import periods.Period39
import periods.Period40
import periods.Period41
import periods.Period42
import periods.Period43
import periods.Period44
import periods.Period45
import periods.Period46
import periods.Period47
import periods.Period48
import periods.Period49
import periods.Period50
import periods.Period51
import periods.Period52
import periods.Period53
import periods.Period54
import periods.Period55
import periods.Period56
import periods.Period57
import periods.Period58
import periods.Period59
import periods.Period60
import periods.Period61
import periods.Period62
import periods.Period63
import periods.Period64
import periods.Period65

theorem certified_table_intervals : tableAllIntervals acceptedAt = rationalScreenIntervals := by
  apply tableAllIntervals_eq
  intro p hp
  rw [Finset.mem_Icc] at hp
  have hlo := hp.1
  have hhi := hp.2
  interval_cases p
  · exact certified_period_9
  · exact certified_period_10
  · exact certified_period_11
  · exact certified_period_12
  · exact certified_period_13
  · exact certified_period_14
  · exact certified_period_15
  · exact certified_period_16
  · exact certified_period_17
  · exact certified_period_18
  · exact certified_period_19
  · exact certified_period_20
  · exact certified_period_21
  · exact certified_period_22
  · exact certified_period_23
  · exact certified_period_24
  · exact certified_period_25
  · exact certified_period_26
  · exact certified_period_27
  · exact certified_period_28
  · exact certified_period_29
  · exact certified_period_30
  · exact certified_period_31
  · exact certified_period_32
  · exact certified_period_33
  · exact certified_period_34
  · exact certified_period_35
  · exact certified_period_36
  · exact certified_period_37
  · exact certified_period_38
  · exact certified_period_39
  · exact certified_period_40
  · exact certified_period_41
  · exact certified_period_42
  · exact certified_period_43
  · exact certified_period_44
  · exact certified_period_45
  · exact certified_period_46
  · exact certified_period_47
  · exact certified_period_48
  · exact certified_period_49
  · exact certified_period_50
  · exact certified_period_51
  · exact certified_period_52
  · exact certified_period_53
  · exact certified_period_54
  · exact certified_period_55
  · exact certified_period_56
  · exact certified_period_57
  · exact certified_period_58
  · exact certified_period_59
  · exact certified_period_60
  · exact certified_period_61
  · exact certified_period_62
  · exact certified_period_63
  · exact certified_period_64
  · exact certified_period_65
