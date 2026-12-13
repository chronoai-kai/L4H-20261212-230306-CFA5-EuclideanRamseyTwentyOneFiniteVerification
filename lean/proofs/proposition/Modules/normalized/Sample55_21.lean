import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (21 * (maximumGapScale / 10) : ℕ) 15597101520 =
      [0, 5121436320, 5121436320, 35384469120, 35384469120, 37246809600, 37246809600, 55870214400, 55870214400, 74493619200, 74493619200, 77287129920, 103825481760, 103825481760, 107550162720, 114533939520, 114533939520, 115465109760, 115465109760, 123380056800, 123380056800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 21 15597101520 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 21 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 21 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 21 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 21 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 21 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 21 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 21 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 21 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 21 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 21 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 21 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 21 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 21 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 21 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 21 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 21 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 21 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 21 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 21 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 21 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 21 20 30263032800 = true := by
  decide +kernel

theorem exactSample_55_21 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((21 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 21 (by decide) 30263032800 15597101520 ?_ witnessGap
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
