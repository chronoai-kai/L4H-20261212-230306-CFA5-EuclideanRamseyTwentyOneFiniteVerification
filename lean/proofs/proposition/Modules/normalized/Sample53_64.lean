import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (64 * (maximumGapScale / 10) : ℕ) 72165693600 =
      [0, 0, 6983776800, 6983776800, 9311702400, 17692234560, 17692234560, 19554575040, 19554575040, 36315639360, 36315639360, 42833831040, 42833831040, 73096863840, 73096863840, 89857928160, 89857928160, 117793035360, 117793035360, 121983301440, 121983301440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 64 72165693600 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 64 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 64 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 64 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 64 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 64 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 64 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 64 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 64 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 64 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 64 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 64 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 64 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 64 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 64 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 64 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 64 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 64 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 64 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 64 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 64 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 64 20 30263032800 = true := by
  decide +kernel

theorem exactSample_53_64 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((64 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 64 (by decide) 30263032800 72165693600 ?_ witnessGap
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
