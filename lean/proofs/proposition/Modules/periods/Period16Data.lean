import TableIntervals

def accepted16 : List (ℕ × ℤ) :=
  []

def rejected16_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,32590958400),
  (2,6651216000),
  (3,21184122960),
  (4,0),
  (5,0),
  (6,7914947040),
  (7,19554575040),
  (8,0),
  (9,1629547920),
  (10,0),
  (11,16026872400),
  (12,9813101760),
  (13,1396755360),
  (14,2158621920),
  (15,0),
  (16,3724680960),
  (17,1486290960),
  (18,3259095840),
  (19,1163962800)]

def rejected16_1 : List (ℕ × ℤ) :=
  [(20,0),
  (21,13967553600),
  (22,24337404000),
  (23,10010080080),
  (24,1862340480),
  (25,0),
  (26,21882500640),
  (27,4655851200),
  (28,2454903360),
  (29,7004939760),
  (30,0),
  (31,11872420560),
  (32,0),
  (33,1241560320),
  (34,4190266080),
  (35,0),
  (36,13346773440),
  (37,2560718160),
  (38,5587021440),
  (39,4190266080)]

def rejected16_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,13501968480),
  (42,5587021440),
  (43,13269175920),
  (44,5276631360),
  (45,0),
  (46,4190266080),
  (47,13812358560),
  (48,3724680960),
  (49,6750984240),
  (50,0),
  (51,11618465040),
  (52,8041924800),
  (53,1396755360),
  (54,21882500640),
  (55,0),
  (56,1862340480),
  (57,8613324720),
  (58,24337404000),
  (59,4655851200)]

def rejected16_3 : List (ℕ × ℤ) :=
  [(60,0),
  (61,1629547920),
  (62,3259095840),
  (63,3635145360),
  (64,0),
  (65,0),
  (66,2158621920),
  (67,17226649440),
  (68,8810303040),
  (69,2596532400),
  (70,0),
  (71,16993856880),
  (72,0),
  (73,28866277440),
  (74,7914947040),
  (75,0),
  (76,0),
  (77,30495825360),
  (78,6651216000),
  (79,23279256000)]

def rejected16 : List (ℕ × ℤ) := rejected16_0 ++ rejected16_1 ++ rejected16_2 ++ rejected16_3

theorem checked_keys_16 : (accepted16.map Prod.fst).toFinset ∪
    (rejected16.map Prod.fst).toFinset = Finset.range (5*16) := by
  decide +kernel

theorem period_card_16 : (tablePeriodIntervals 16 accepted16).card = 0 := by
  decide +kernel

theorem admissible_16 : ∀ entry ∈ accepted16, tableEntryAdmissible 16 entry := by
  simp [accepted16]

private theorem rejection_0 : rejectionChecks 16 rejected16_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 16 rejected16_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 16 rejected16_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 16 rejected16_3 = true := by
  decide +kernel

theorem checked_rejections_16 : ∀ entry ∈ rejected16,
    (((16-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((16 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 16 (by decide)
  simp only [rejected16, rejectionChecks_append,
    show (rejectionChecks 16 rejected16_0) = true from rejection_0, show (rejectionChecks 16 rejected16_1) = true from rejection_1, show (rejectionChecks 16 rejected16_2) = true from rejection_2, show (rejectionChecks 16 rejected16_3) = true from rejection_3, Bool.and_true]
