import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1551950400 (.node 894413520 (.node 698377680 (.node 529074000 (.leaf 432329040) .empty) (.leaf 864658080)) (.node 1034633600 (.leaf 931170240) (.leaf 1383061680))) (.node 2298826530 (.node 2095133040 (.leaf 1978736760) (.leaf 2146864720)) (.node 2494206000 (.leaf 2405523120) (.leaf 2560718160))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3788169840 (.node 3092815440 (.node 3026303280 (.node 2871108240 (.leaf 2664181520) .empty) (.leaf 3068629200)) (.node 3491888400 (.leaf 3181498320) (.leaf 3691424880))) (.node 4293729440 (.node 4123753920 (.leaf 3957473520) (.leaf 4190266080)) (.node 4642157520 (.leaf 4597653060) (.leaf 4811046240))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2618916300 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6285399120 (.node 5878012140 (.node 5753301840 (.node 5664618960 (.leaf 5599273680) .empty) (.leaf 5819814000)) (.node 6130204080 (.leaf 5923277360) (.leaf 6181935760))) (.node 6750984240 (.node 6351911280 (.leaf 6327725040) (.leaf 6440594160)) (.node 7024857840 (.leaf 6950520720) (.leaf 7047265680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8496928440 (.node 7856748900 (.node 7449361920 (.leaf 7382849760) (.leaf 7766806320)) (.node 8070142080 (.leaf 7901253360) (.leaf 8176838670))) (.node 9078909840 (.node 8923714800 (.leaf 8858369520) (.leaf 9012397680)) (.node 9389299920 (.leaf 9182373200) (.leaf 9441031600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7216569360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 5237832600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10641945600 (.node 10209616560 (.node 9699690000 (.node 9611007120 (.leaf 9586820880) .empty) (.leaf 10010080080)) (.node 10306361520 (.leaf 10283953680) (.leaf 10475665200))) (.node 11115844740 (.node 11025902160 (.leaf 10708457760) (.leaf 11074274640)) (.node 11435934510 (.leaf 11329237920) (.leaf 11639628000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12803590800 (.node 12338005680 (.node 12182810640 (.leaf 11756024280) (.leaf 12271493520)) (.node 12648395760 (.leaf 12441469040) (.leaf 12700127440))) (.node 13563229680 (.node 13269175920 (.leaf 12958785840) (.leaf 13543049520)) (.node 13734761040 (.leaf 13565457360) (.leaf 13901041440))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11672884080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15015120120 (.node 14588333760 (.node 14333370480 (.node 14284998000 (.leaf 14200346160) .empty) (.leaf 14374940580)) (.node 14898723840 (.leaf 14695030350) (.leaf 14931979920))) (.node 15700564880 (.node 15530589360 (.leaf 15441906480) (.leaf 15597101520)) (.node 15925749840 (.leaf 15907491600) (.leaf 16062686640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17420643240 (.node 16822325520 (.node 16735198480 (.leaf 16528271760) (.leaf 16802145360)) (.node 16993856880 (.leaf 16824553200) (.leaf 17160137280))) (.node 17634036420 (.node 17544093840 (.leaf 17459442000) (.leaf 17592466320)) (.node 17954126190 (.leaf 17847429600) (.leaf 18157819680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16217881680 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13967553600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9544494960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19994294320 (.node 19184845680 (.node 18856197360 (.node 18789685200 (.leaf 18274215960) .empty) (.leaf 18959660720)) (.node 19476977520 (.leaf 19321782480) (.leaf 19787367600))) (.node 20419233120 (.node 20252952720 (.leaf 20083649040) (.leaf 20369349000)) (.node 20718537840 (.leaf 20679739080) (.leaf 20803189680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22048781040 (.node 21450171600 (.node 21213222030 (.node 21106525440 (.leaf 20893132260) .empty) (.leaf 21416915520)) (.node 21527185680 (.leaf 21522730320) (.leaf 21533311800))) (.node 22580878320 (.node 22443941520 (.leaf 22115293200) (.leaf 22481110080)) (.node 22994731760 (.leaf 22736073360) (.leaf 23046463440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20851562160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24676011360 (.node 24062285520 (.node 23938834920 (.node 23512048560 (.leaf 23342744880) .empty) (.leaf 23977633680)) (.node 24152228100 (.leaf 24110658000) (.leaf 24365621280))) (.node 24792407640 (.node 24781826160 (.leaf 24709267440) (.leaf 24786281520)) (.node 25307876880 (.leaf 24826641840) (.leaf 25374389040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27091234170 (.node 26253827600 (.node 25839974160 (.leaf 25740205920) (.leaf 25995169200)) (.node 26512486000 (.leaf 26305559280) (.leaf 26771144400))) (.node 27369753840 (.node 27236729520 (.leaf 27197930760) (.leaf 27321381360)) (.node 27624717120 (.leaf 27411323940) (.leaf 27935107200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25703037360 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23253390160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 29512923440 (.node 28999301760 (.node 28085737680 (.node 28051503480 (.leaf 28040922000) .empty) (.leaf 28566972720)) (.node 29254265040 (.leaf 29099070000) (.leaf 29491141680))) (.node 30030240240 (.node 29771581840 (.leaf 29564655120) (.leaf 29875045200)) (.node 30457026600 (.leaf 30350330010) (.leaf 30495825360))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31344833520 (.node 31194203040 (.node 30670419780 (.leaf 30628849680) (.leaf 30883812960)) (.node 31300017840 (.leaf 31227459120) (.leaf 31310599320))) (.node 32358165840 (.node 31826068560 (.leaf 31401129760) (.leaf 32258397600)) (.node 32690726640 (.leaf 32513360880) (.leaf 32750237520))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30580477200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 33839573040 (.node 33609425850 (.node 33289336080 (.node 33134141040 (.leaf 33030677680) .empty) (.leaf 33547994480)) (.node 33727533840 (.leaf 33716122440) (.leaf 33754921200))) (.node 34453298880 (.node 33929515620 (.leaf 33887945520) (.leaf 34142908800)) (.node 34603929360 (.leaf 34559113680) (.leaf 34660225600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 36393236880 (.node 35772456720 (.node 35517493440 (.leaf 35500865400) (.leaf 35617261680)) (.node 36082846800 (.leaf 35949822480) (.leaf 36289773520))) (.node 36975218280 (.node 36807090320 (.leaf 36548431920) (.leaf 36868521690)) (.node 37014017040 (.leaf 36986629680) (.leaf 37098668880))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 35278654320 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32823750960 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27968363280 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18191075760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 38776589280 (.node 37712394720 (.node 37455097680 (.node 37402004640 (.leaf 37188611460) .empty) (.leaf 37479602160)) (.node 37919321440 (.leaf 37818209520) (.leaf 38537750160))) (.node 39341942640 (.node 39031552560 (.leaf 38876357520) (.leaf 39208918320)) (.node 39652332720 (.leaf 39548869360) (.leaf 39807527760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40661100480 (.node 40273112880 (.node 40234314120 (.node 40127617530 (.leaf 40066186160) .empty) (.leaf 40245725520)) (.node 40447707300 (.leaf 40406137200) (.leaf 40583502960))) (.node 41077305360 (.node 40738698000 (.leaf 40714193520) (.leaf 40971490560)) (.node 41902660800 (.leaf 41796846000) (.leaf 42035685120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 39962722800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43066623600 (.node 42628425840 (.node 42468014160 (.node 42426444060 (.leaf 42290648400) .empty) (.leaf 42601038480)) (.node 42807965200 (.leaf 42639837240) (.leaf 42911428560))) (.node 86366039760 (.node 86299527600 (.leaf 86210844720) (.leaf 86323713840)) (.node 86728161520 (.leaf 86521234800) (.leaf 86773426740))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 87413606280 (.node 87132885840 (.node 86986819920 (.leaf 86898137040) (.leaf 87093516510)) (.node 87297210000 (.leaf 87245478320) (.leaf 87330466080))) (.node 88357709440 (.node 87840392640 (.leaf 87762795120) (.leaf 88009281360)) (.node 88497929520 (.leaf 88461172800) (.leaf 88693965360))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 86831624880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 42135453360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 90090720720 (.node 89582809680 (.node 89469940560 (.node 89392343040 (.leaf 88960014000) .empty) (.leaf 89558623440)) (.node 89987257360 (.leaf 89625135600) (.leaf 90032522580))) (.node 90352612350 (.node 90245915760 (.leaf 90157232880) (.leaf 90302350320)) (.node 90401110800 (.leaf 90391981680) (.leaf 90504574160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 92219109840 (.node 91099488480 (.node 90672702120 (.leaf 90589561920) (.leaf 91021890960)) (.node 91953061200 (.leaf 91720268640) (.leaf 92122364880))) (.node 92841905520 (.node 92729036400 (.leaf 92651438880) (.leaf 92817719280)) (.node 93202789680 (.leaf 93078225240) (.leaf 93246353200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 90556305840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 93815401680 (.node 93611708190 (.node 93505011600 (.node 93416328720 (.leaf 93349816560) .empty) (.leaf 93561446160)) (.node 93660206640 (.leaf 93651077520) (.leaf 93763670000))) (.node 94979364480 (.node 93931797960 (.leaf 93848657760) (.leaf 94280986800)) (.node 95478205680 (.leaf 95212157040) (.leaf 95677742160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 96505449040 (.node 96076815120 (.node 96026931000 (.leaf 95988132240) (.leaf 96033777840)) (.node 96337321080 (.leaf 96101001360) (.leaf 96461885520))) (.node 96764107440 (.node 96608912400 (.leaf 96550714260) (.leaf 96675424560)) (.node 96870804030 (.leaf 96820542000) (.leaf 96910173360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 95910534720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 93291618420 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 88863269040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 98737301520 (.node 97540082640 (.node 97107753600 (.node 97074497520 (.leaf 97022765840) .empty) (.leaf 97190893800)) (.node 98238460320 (.leaf 98138692080) (.leaf 98652313760))) (.node 99360097200 (.node 99169630560 (.leaf 98936838000) (.leaf 99292873680)) (.node 99764544880 (.leaf 99596416920) (.leaf 99809810100))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 100488788400 (.node 100281861680 (.node 100079637840 (.leaf 100023203280) (.leaf 100178398320)) (.node 100366849440 (.leaf 100333593360) (.leaf 100449989640))) (.node 101497556160 (.node 101166745680 (.leaf 100799178480) (.leaf 101397787920)) (.node 101996397360 (.leaf 101911409600) (.leaf 102195933840))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 99868008240 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 103338733680 (.node 103023640720 (.node 102748816170 (.node 102619193040 (.leaf 102551969520) .empty) (.leaf 102855512760)) (.node 103127104080 (.leaf 103068905940) (.leaf 103282299120))) (.node 103625945280 (.node 103540957520 (.leaf 103437494160) (.leaf 103592689200)) (.node 103747884240 (.leaf 103709085480) (.leaf 104058274320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 105811065360 (.node 105170505440 (.node 104756652000 (.leaf 104656883760) (.leaf 104934669840)) (.node 105455029680 (.leaf 105255493200) (.leaf 105687822240))) (.node 106328001780 (.node 106007912010 (.leaf 105878288880) (.leaf 106114608600)) (.node 106541394960 (.leaf 106386199920) (.leaf 106597829520))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 104425841520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 102428726400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 108193765680 (.node 107006980080 (.node 106885041120 (.node 106851785040 (.leaf 106800053360) .empty) (.leaf 106968181320)) (.node 107317370160 (.leaf 107058711760) (.leaf 107915979600))) (.node 109130701680 (.node 108714125520 (.leaf 108514589040) (.leaf 108946918080)) (.node 109373704440 (.leaf 109267007850) (.leaf 109587097620))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 111158447400 (.node 110110880880 (.node 109856925360 (.leaf 109800490800) (.leaf 110059149200)) (.node 110317807600 (.leaf 110266075920) (.leaf 110576466000))) (.node 111973221360 (.node 111452861520 (.leaf 111175075440) (.leaf 111773684880)) (.node 112389797520 (.leaf 112206013920) (.leaf 112526103690))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 109645295760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 113835561840 (.node 113318245040 (.node 113059586640 (.node 112904391600 (.leaf 112846193460) .empty) (.leaf 113116021200)) (.node 113525171760 (.leaf 113369976720) (.leaf 113576903440))) (.node 115232317200 (.node 114711957360 (.leaf 114434171280) (.leaf 115032780720)) (.node 115785199530 (.leaf 115465109760) (.leaf 115891896120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 117611974480 (.node 116629072560 (.node 116375117040 (.leaf 116318682480) (.leaf 116577340880)) (.node 117094657680 (.leaf 116784267600) (.leaf 117560242800))) (.node 118291876560 (.node 117814198320 (.leaf 117693267120) (.leaf 118084026060)) (.node 118491413040 (.leaf 118297419240) (.leaf 118724205600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 116105289300 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 112632800280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 106696590000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 96919302480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 37147041360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 7 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 43066623600 =
      [0, 0, 5121436320, 5121436320, 7449361920, 7449361920, 11639628000, 46558512000, 46558512000, 58663725120, 58663725120, 72631278720, 72631278720, 85667662080, 85667662080, 104291066880, 104291066880, 106618992480, 106618992480, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 7 43066623600 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 7 20 phases = true := by
  decide +kernel

theorem exactSample_65_7 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 7 (by decide) 34918884000 43066623600 phases ?_ phasesBound witnessGap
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
