import CoverageCertificates
import periods.Period9Data
import periods.Period10Data
import periods.Period11Data
import periods.Period12Data
import periods.Period13Data
import periods.Period14Data
import periods.Period15Data
import periods.Period16Data
import periods.Period17Data
import periods.Period18Data
import periods.Period19Data
import periods.Period20Data
import periods.Period21Data
import periods.Period22Data
import periods.Period23Data
import periods.Period24Data
import periods.Period25Data
import periods.Period26Data
import periods.Period27Data
import periods.Period28Data
import periods.Period29Data
import periods.Period30Data
import periods.Period31Data
import periods.Period32Data
import periods.Period33Data
import periods.Period34Data
import periods.Period35Data
import periods.Period36Data
import periods.Period37Data
import periods.Period38Data
import periods.Period39Data
import periods.Period40Data
import periods.Period41Data
import periods.Period42Data
import periods.Period43Data
import periods.Period44Data
import periods.Period45Data
import periods.Period46Data
import periods.Period47Data
import periods.Period48Data
import periods.Period49Data
import periods.Period50Data
import periods.Period51Data
import periods.Period52Data
import periods.Period53Data
import periods.Period54Data
import periods.Period55Data
import periods.Period56Data
import periods.Period57Data
import periods.Period58Data
import periods.Period59Data
import periods.Period60Data
import periods.Period61Data
import periods.Period62Data
import periods.Period63Data
import periods.Period64Data
import periods.Period65Data

def acceptedAt : ℕ → List (ℕ × ℤ)
  | 9 => accepted9
  | 10 => accepted10
  | 11 => accepted11
  | 12 => accepted12
  | 13 => accepted13
  | 14 => accepted14
  | 15 => accepted15
  | 16 => accepted16
  | 17 => accepted17
  | 18 => accepted18
  | 19 => accepted19
  | 20 => accepted20
  | 21 => accepted21
  | 22 => accepted22
  | 23 => accepted23
  | 24 => accepted24
  | 25 => accepted25
  | 26 => accepted26
  | 27 => accepted27
  | 28 => accepted28
  | 29 => accepted29
  | 30 => accepted30
  | 31 => accepted31
  | 32 => accepted32
  | 33 => accepted33
  | 34 => accepted34
  | 35 => accepted35
  | 36 => accepted36
  | 37 => accepted37
  | 38 => accepted38
  | 39 => accepted39
  | 40 => accepted40
  | 41 => accepted41
  | 42 => accepted42
  | 43 => accepted43
  | 44 => accepted44
  | 45 => accepted45
  | 46 => accepted46
  | 47 => accepted47
  | 48 => accepted48
  | 49 => accepted49
  | 50 => accepted50
  | 51 => accepted51
  | 52 => accepted52
  | 53 => accepted53
  | 54 => accepted54
  | 55 => accepted55
  | 56 => accepted56
  | 57 => accepted57
  | 58 => accepted58
  | 59 => accepted59
  | 60 => accepted60
  | 61 => accepted61
  | 62 => accepted62
  | 63 => accepted63
  | 64 => accepted64
  | 65 => accepted65
  | _ => []

private def countAt : ℕ → ℕ
  | 9 => 2
  | 13 => 6
  | 14 => 2
  | 17 => 8
  | 18 => 6
  | 21 => 12
  | 22 => 4
  | 23 => 8
  | 24 => 4
  | 25 => 10
  | 26 => 8
  | 27 => 6
  | 28 => 2
  | 29 => 14
  | 30 => 4
  | 31 => 6
  | 32 => 6
  | 33 => 12
  | 34 => 20
  | 35 => 10
  | 36 => 10
  | 37 => 20
  | 38 => 14
  | 39 => 16
  | 40 => 6
  | 41 => 14
  | 42 => 18
  | 43 => 12
  | 44 => 12
  | 45 => 18
  | 46 => 16
  | 47 => 16
  | 48 => 14
  | 49 => 24
  | 50 => 20
  | 51 => 16
  | 52 => 18
  | 53 => 28
  | 54 => 20
  | 55 => 22
  | 56 => 18
  | 57 => 28
  | 58 => 24
  | 59 => 20
  | 60 => 18
  | 61 => 26
  | 62 => 30
  | 63 => 28
  | 64 => 22
  | 65 => 30
  | _ => 0

private theorem period_card (p : ℕ) (hlo : 9 ≤ p) (hhi : p ≤ 65) :
    (tablePeriodIntervals p (acceptedAt p)).card = countAt p := by
  interval_cases p
  · exact period_card_9
  · exact period_card_10
  · exact period_card_11
  · exact period_card_12
  · exact period_card_13
  · exact period_card_14
  · exact period_card_15
  · exact period_card_16
  · exact period_card_17
  · exact period_card_18
  · exact period_card_19
  · exact period_card_20
  · exact period_card_21
  · exact period_card_22
  · exact period_card_23
  · exact period_card_24
  · exact period_card_25
  · exact period_card_26
  · exact period_card_27
  · exact period_card_28
  · exact period_card_29
  · exact period_card_30
  · exact period_card_31
  · exact period_card_32
  · exact period_card_33
  · exact period_card_34
  · exact period_card_35
  · exact period_card_36
  · exact period_card_37
  · exact period_card_38
  · exact period_card_39
  · exact period_card_40
  · exact period_card_41
  · exact period_card_42
  · exact period_card_43
  · exact period_card_44
  · exact period_card_45
  · exact period_card_46
  · exact period_card_47
  · exact period_card_48
  · exact period_card_49
  · exact period_card_50
  · exact period_card_51
  · exact period_card_52
  · exact period_card_53
  · exact period_card_54
  · exact period_card_55
  · exact period_card_56
  · exact period_card_57
  · exact period_card_58
  · exact period_card_59
  · exact period_card_60
  · exact period_card_61
  · exact period_card_62
  · exact period_card_63
  · exact period_card_64
  · exact period_card_65

theorem certified_interval_count : (tableAllIntervals acceptedAt).card = 728 := by
  rw [tableAllIntervals_card]
  calc
    _ = ∑ p ∈ Finset.Icc 9 65, countAt p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_Icc] at hp
      exact period_card p hp.1 hp.2
    _ = 728 := by decide +kernel
