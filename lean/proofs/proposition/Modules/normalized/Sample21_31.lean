import NatCertificate

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (31 * (maximumGapScale / 10) : ℕ) 8846117280 =
      [0, 2327925600, 3491888400, 5121436320, 6285399120, 7216569360, 12803590800, 13269175920, 15364308960, 16295479200, 19787367600, 20252952720, 20951330400, 24443218800, 26072766720, 27935107200, 29331862560, 32823750960, 34220506320, 44696171520, 44696171520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 31 8846117280 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 21 31 0 10475665200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 21 31 1 10475665200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 21 31 2 10475665200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 21 31 3 10475665200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 21 31 4 10475665200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 21 31 5 10475665200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 21 31 6 10475665200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 21 31 7 10475665200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 21 31 8 10475665200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 21 31 9 10475665200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 21 31 10 10475665200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 21 31 11 10475665200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 21 31 12 10475665200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 21 31 13 10475665200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 21 31 14 10475665200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 21 31 15 10475665200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 21 31 16 10475665200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 21 31 17 10475665200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 21 31 18 10475665200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 21 31 19 10475665200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 21 31 20 10475665200 = true := by
  decide +kernel

theorem exactSample_21_31 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((31 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 21 31 (by decide) 10475665200 8846117280 ?_ witnessGap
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
