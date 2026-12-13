import NatCertificate

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (31 * (maximumGapScale / 10) : ℕ) 38610308880 =
      [0, 3658168800, 4655851200, 5986094400, 7781922720, 10774969920, 11373579360, 17027112960, 19621087200, 22015524960, 23611816800, 23611816800, 38377516320, 44363610720, 46358975520, 46691536320, 48952949760, 49551559200, 55338117120, 56335799520, 59860944000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 31 38610308880 = 14765699520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 27 31 0 14765699520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 27 31 1 14765699520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 27 31 2 14765699520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 27 31 3 14765699520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 27 31 4 14765699520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 27 31 5 14765699520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 27 31 6 14765699520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 27 31 7 14765699520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 27 31 8 14765699520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 27 31 9 14765699520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 27 31 10 14765699520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 27 31 11 14765699520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 27 31 12 14765699520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 27 31 13 14765699520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 27 31 14 14765699520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 27 31 15 14765699520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 27 31 16 14765699520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 27 31 17 14765699520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 27 31 18 14765699520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 27 31 19 14765699520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 27 31 20 14765699520 = true := by
  decide +kernel

theorem exactSample_27_31 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ)/10) =
      ((14765699520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 27 31 (by decide) 14765699520 38610308880 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
