import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 798145920 (.node 220540320 (.node 133024320 (.leaf 0) (.leaf 155195040)) (.node 727476750 (.leaf 465585120) (.leaf 775975200))) (.node 1130706720 (.node 931170240 (.leaf 814773960) (.leaf 989368380)) (.node 1396755360 (.leaf 1163962800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1862340480 (.node 1707145440 (.leaf 1696060080) (.leaf 1739818080)) (.node 2017535520 (.leaf 1978736760) .empty)) (.node 2502520020 (.node 2327925600 (.leaf 2240628390) (.leaf 2361181680)) (.node 2638315680 (.leaf 2593974240) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1463267520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3259095840 (.node 3026303280 (.node 2926535040 (.leaf 2793510720) (.leaf 2948705760)) (.node 3223281600 (.leaf 3187467360) .empty)) (.node 3402352800 (.node 3330724320 (.leaf 3294910080) (.leaf 3366538560)) (.node 3491888400 (.leaf 3438167040) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4015671660 (.node 3841077240 (.node 3724680960 (.leaf 3642518880) (.leaf 3753780030)) (.node 3924217440 (.leaf 3879876000) .empty)) (.node 4263779520 (.node 4157010000 (.leaf 4025941920) (.leaf 4190266080)) (.node 4409364960 (.leaf 4389802560) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3608284680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2677114440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5354228880 (.node 5005040040 (.node 4539454920 (.leaf 4500656160) (.leaf 4655851200)) (.node 5121436320 (.leaf 5054924160) .empty)) (.node 5703417720 (.node 5528823300 (.leaf 5387484960) (.leaf 5587021440)) (.node 5742216480 (.leaf 5720045760) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6617959920 (.node 6052606560 (.node 5952838320 (.leaf 5819814000) (.leaf 5975009040)) (.node 6595789200 (.leaf 6518191680) .empty)) (.node 6983776800 (.node 6850752480 (.leaf 6750984240) (.leaf 6867380520)) (.node 7183313280 (.leaf 7041974940) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5783057280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7914947040 (.node 7565758200 (.node 7449361920 (.leaf 7303866570) (.leaf 7515874080)) (.node 7848434880 (.leaf 7778010240) .empty)) (.node 8161433280 (.node 8070142080 (.leaf 8031343320) (.leaf 8147739600)) (.node 8307018720 (.leaf 8180995680) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8846117280 (.node 8690922240 (.node 8544856320 (.leaf 8413788240) (.leaf 8555126580)) (.node 8817018210 (.leaf 8729721000) .empty)) (.node 9132631200 (.node 9078909840 (.leaf 8928279360) (.leaf 9096816960)) (.node 9204259680 (.leaf 9168445440) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8380532160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7216569360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4423058640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9826296480 (.node 9544494960 (.node 9311702400 (.leaf 9275888160) (.leaf 9347516640)) (.node 9777287520 (.leaf 9644263200) .empty)) (.node 10242872640 (.node 9976824000 (.leaf 9932482560) (.leaf 10068278220)) (.node 10475665200 (.leaf 10330169850) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11174042880 (.node 10874738160 (.node 10708457760 (.leaf 10592061480) (.leaf 10863652800)) (.node 11107530720 (.leaf 10941250320) .empty)) (.node 11484432960 (.node 11406835440 (.leaf 11290439160) (.leaf 11440091520)) (.node 11639628000 (.leaf 11581429860) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10553262720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12415603200 (.node 12105213120 (.node 11794823040 (.leaf 11772652320) (.leaf 11843321490)) (.node 12350257920 (.leaf 12296924640) .empty)) (.node 12680347680 (.node 12570798240 (.leaf 12437773920) (.leaf 12670566480)) (.node 13036383360 (.leaf 12803590800) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13568480640 (.node 13356473130 (.node 13269175920 (.leaf 13094581500) (.leaf 13335688080)) (.node 13501968480 (.leaf 13447193760) .empty)) (.node 13901041440 (.node 13657163520 (.leaf 13618364760) (.leaf 13869535680)) (.node 14233602240 (.leaf 13967553600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13063770720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11756024280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15041980800 (.node 14782327560 (.node 14510736240 (.leaf 14433138720) (.leaf 14607733140)) (.node 15006166560 (.leaf 14898723840) .empty)) (.node 30362801040 (.node 15113609280 (.leaf 15077795040) (.leaf 15131516400)) (.node 30495825360 (.leaf 30372582240) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31260715200 (.node 31048707690 (.node 30786816060 (.leaf 30756005280) (.leaf 30961410480)) (.node 31194203040 (.leaf 31139428320) .empty)) (.node 31582190640 (.node 31349398080 (.leaf 31310599320) (.leaf 31522851360)) (.node 31659788160 (.leaf 31593276000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30728617920 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32590958400 (.node 32474562120 (.node 32202970800 (.leaf 32125373280) (.leaf 32299967700)) (.node 32566453920 (.leaf 32561859330) .empty)) (.node 32823750960 (.node 32770029600 (.leaf 32734215360) (.leaf 32805843840)) (.node 32877472320 (.leaf 32841658080) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33721665120 (.node 33389104320 (.node 32984915040 (.leaf 32949100800) (.leaf 33056543520)) (.node 33677323680 (.leaf 33522128640) .empty)) (.node 34085731680 (.node 33987713760 (.leaf 33813119340) (.leaf 34054225920)) (.node 34298103840 (.leaf 34220506320) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32913286560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31925836800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14277943680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9240073920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35151676560 (.node 34686091440 (.node 34453298880 (.leaf 34386786720) (.leaf 34619579280)) (.node 34891496640 (.leaf 34860685860) (.leaf 34918884000))) (.node 35517493440 (.node 35284700880 (.leaf 35274919680) (.leaf 35384469120)) (.node 35658342720 (.leaf 35539664160) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36373837500 (.node 36182615040 (.node 36111945870 (.leaf 36041765760) (.leaf 36160444320)) (.node 36315639360 (.leaf 36199243080) .empty)) (.node 36781224480 (.node 36548431920 (.leaf 36470834400) (.leaf 36609693120)) (.node 37014017040 (.leaf 36847736640) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35850054240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37625097510 (.node 37363205880 (.node 37246809600 (.leaf 37091614560) (.leaf 37313321760)) (.node 37479602160 (.leaf 37402004640) .empty)) (.node 38022784800 (.node 37886989140 (.leaf 37712394720) (.leaf 37978443360)) (.node 38177979840 (.leaf 38128970880) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 38858450400 (.node 38751007680 (.node 38679379200 (.leaf 38643564960) (.leaf 38715193440)) (.node 38822636160 (.leaf 38786821920) .empty)) (.node 39138249150 (.node 38894264640 (.leaf 38876357520) (.leaf 39109150080)) (.node 39264345120 (.leaf 39225546360) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38311004160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37080529200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39885125280 (.node 39774271680 (.node 39541479120 (.leaf 39410411040) (.leaf 39574735200)) (.node 39807527760 (.leaf 39793834080) .empty)) (.node 40177257120 (.node 40106832480 (.leaf 40040320320) (.leaf 40117917840)) (.node 40439393280 (.leaf 40389509160) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40971490560 (.node 40738698000 (.node 40651400790 (.leaf 40560680160) (.leaf 40652932320)) (.node 40913292420 (.leaf 40771954080) .empty)) (.node 41337307440 (.node 41104514880 (.leaf 41087886840) (.leaf 41204283120)) (.node 41437075680 (.leaf 41359478160) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 40505905440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 42235221600 (.node 42164552430 (.node 42019057080 (.leaf 41902660800) (.leaf 42135453360)) (.node 42213050880 (.leaf 42172210080) .empty)) (.node 42567782400 (.node 42368245920 (.leaf 42251849640) (.leaf 42426444060)) (.node 42833831040 (.leaf 42601038480) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43798257360 (.node 43454611200 (.node 43299416160 (.leaf 42950227320) (.leaf 43415812440)) (.node 43765001280 (.leaf 43532208720) .empty)) (.node 44075391360 (.node 43939595700 (.leaf 43929325440) (.leaf 44031049920)) (.node 44230586400 (.leaf 44114190120) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42900343200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41592270720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39400140780 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44660357280 (.node 44552914560 (.node 44385781440 (.leaf 44363610720) (.leaf 44463378960)) (.node 44624543040 (.leaf 44588728800) .empty)) (.node 44803614240 (.node 44731985760 (.leaf 44696171520) (.leaf 44767800000)) (.node 45006561600 (.leaf 44928964080) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 45594085680 (.node 45316951680 (.node 45161756640 (.leaf 45079594560) (.leaf 45278152920)) (.node 45452747340 (.leaf 45361293120) .empty)) (.node 45937731840 (.node 45714638970 (.leaf 45627341760) (.leaf 45860134320)) (.node 46092926880 (.leaf 45976530600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45028732320 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 46965898980 (.node 46558512000 (.node 46442115720 (.leaf 46259207280) (.leaf 46491999840)) (.node 46824560640 (.leaf 46791304560) .empty)) (.node 47179292160 (.node 47140493400 (.leaf 47024097120) (.leaf 47157121440)) (.node 47489682240 (.leaf 47227790610) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 48448239840 (.node 48188059920 (.node 47955267360 (.leaf 47822243040) (.leaf 48055035600)) (.node 48420852480 (.leaf 48287828160) .empty)) (.node 48740942250 (.node 48653645040 (.leaf 48479050620) (.leaf 48739410720)) (.node 48886437600 (.leaf 48831662880) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 47800072320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 46215449280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 49598508960 (.node 49285510560 (.node 49215085920 (.leaf 49002833880) (.leaf 49274425200)) (.node 49584815280 (.leaf 49352022720) .empty)) (.node 49850863920 (.node 49701211560 (.leaf 49618071360) (.leaf 49817607840)) (.node 49992202260 (.leaf 49895205360) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 50515985520 (.node 50283192960 (.node 50254093890 (.leaf 50166796680) (.leaf 50258688480)) (.node 50498078400 (.leaf 50462264160) .empty)) (.node 50641335360 (.node 50569706880 (.leaf 50533892640) (.leaf 50605521120)) (.node 50712963840 (.leaf 50677149600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 50127997920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51746460480 (.node 51413899680 (.node 51214363200 (.leaf 51081338880) (.leaf 51369558240)) (.node 51679948320 (.leaf 51505353900) .empty)) (.node 52029137160 (.node 51912740880 (.leaf 51767245530) (.leaf 51990338400)) (.node 52145533440 (.leaf 52079021280) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 53018505540 (.node 52843911120 (.node 52611118560 (.leaf 52378326000) (.leaf 52782649920)) (.node 52967154240 (.leaf 52921508640) .empty)) (.node 53231898720 (.node 53193099960 (.leaf 53076703680) (.leaf 53209728000)) (.node 53542288800 (.leaf 53350577280) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52311813840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 50748778080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 48952949760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 44312748480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34336902600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 33 38 18357356160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (38 * (maximumGapScale / 10) : ℕ) 46491999840 =
      [0, 997682400, 7316337600, 9311702400, 11373579360, 11972188800, 17160137280, 17359673760, 21483427680, 25274620800, 31460251680, 33256080000, 33256080000, 51613436160, 56601848160, 60592577760, 61257699360, 64184234400, 64383770880, 71567084160, 73562448960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 38 46491999840 = 18357356160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 33 38 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 33 38 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 33 38 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 33 38 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 33 38 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 33 38 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 33 38 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 33 38 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 33 38 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 33 38 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 33 38 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 33 38 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 33 38 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 33 38 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 33 38 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 33 38 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 33 38 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 33 38 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 33 38 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 33 38 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 33 38 20 phases = true := by
  decide +kernel

theorem exactSample_33_38 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((38 : ℕ) : ℝ)/10) =
      ((18357356160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 33 38 (by decide) 18357356160 46491999840 phases ?_ phasesBound witnessGap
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
