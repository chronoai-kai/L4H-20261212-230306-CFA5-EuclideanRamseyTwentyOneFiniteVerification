import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 997682400 (.node 698377680 (.node 268606800 (.node 145495350 (.leaf 129329200) .empty) (.leaf 529074000)) (.node 853572720 (.leaf 831402000) (.leaf 872972100))) (.node 1862340480 (.node 1496523600 (.node 1422621200 (.leaf 1343034000) .empty) (.leaf 1745944200)) (.node 2095133040 (.leaf 1939938000) (.leaf 2122520400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3325608000 (.node 2856999600 (.node 2596532400 (.node 2473420950 (.leaf 2457254800) .empty) (.leaf 2715913200)) (.node 3159327600 (.leaf 3026303280) (.leaf 3200897700))) (.node 3824449200 (.node 3703518000 (.leaf 3670959600) (.leaf 3750546800)) (.node 4190266080 (.leaf 4073869800) (.leaf 4267863600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2161645200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5354228880 (.node 4914509600 (.node 4785180400 (.node 4489570800 (.leaf 4472067600) .empty) (.leaf 4801346550)) (.node 5043838800 (.leaf 4924458000) (.leaf 5184925200))) (.node 5998885200 (.node 5528823300 (.leaf 5487253200) (.leaf 5545940400)) (.node 6078472400 (.leaf 6031443600) (.leaf 6152374800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7252383600 (.node 6799993200 (.node 6518191680 (.node 6401795400 (.leaf 6285399120) .empty) (.leaf 6595789200)) (.node 7129272150 (.leaf 6817496400) (.leaf 7242435200))) (.node 7682154480 (.node 7512850800 (.leaf 7371764400) (.leaf 7526959440)) (.node 7856748900 (.leaf 7815178800) (.leaf 7873866000))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6207801600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4450446000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9145422000 (.node 8729721000 (.node 8535727200 (.node 8480300400 (.leaf 8406398000) .empty) (.leaf 8613324720)) (.node 8923714800 (.leaf 8846117280) (.leaf 8979141600))) (.node 9854885040 (.node 9699690000 (.node 9580309200 (.leaf 9570360800) .empty) (.leaf 9840776400)) (.node 10143104400 (.leaf 10010080080) (.leaf 10201791600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11307067200 (.node 10941250320 (.node 10833807600 (.node 10808226000 (.leaf 10734323600) .empty) (.leaf 10863652800)) (.node 11174042880 (.leaf 11057646600) (.leaf 11251640400))) (.node 12027615600 (.node 11700889200 (.leaf 11473347600) (.leaf 11908234800)) (.node 12182810640 (.leaf 12168702000) (.leaf 12338005680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10687294800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13385572200 (.node 13136151600 (.node 13015220400 (.node 12544932400 (.leaf 12529717200) .empty) (.leaf 13062249200)) (.node 13191578400 (.leaf 13161733200) (.leaf 13269175920))) (.node 13634992800 (.node 13579566000 (.leaf 13501968480) (.leaf 13625211600)) (.node 14200346160 (.leaf 14028814800) (.leaf 14236160400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15489658800 (.node 14872858000 (.node 14665931280 (.node 14510736240 (.leaf 14355541200) .empty) (.leaf 14798955600)) (.node 15343146000 (.leaf 14986021050) (.leaf 15390174800))) (.node 15829894080 (.node 15597101520 (.leaf 15519504000) (.leaf 15713497800)) (.node 15953137200 (.leaf 15907491600) (.leaf 15962918400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14258544300 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12471030000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8359369200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17313946650 (.node 16838661840 (.node 16586469900 (.node 16564086000 (.leaf 16528271760) .empty) (.leaf 16683466800)) (.node 17126881200 (.leaf 16993856880) (.leaf 17200783600))) (.node 17925027120 (.node 17817584400 (.node 17718100400 (.leaf 17671071600) .empty) (.leaf 17847429600)) (.node 18281062800 (.leaf 18041423400) (.leaf 18290844000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19641872250 (.node 19011392400 (.node 18914395500 (.node 18856197360 (.leaf 18789685200) .empty) (.leaf 18929710800)) (.node 19321782480 (.leaf 19166587440) (.leaf 19454806800))) (.node 20145510000 (.node 20020160160 (.leaf 19998997200) (.leaf 20046026000)) (.node 20252952720 (.leaf 20175355200) (.leaf 20369349000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18517590000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21399008400 (.node 21184122960 (.node 20845515600 (.node 20618769600 (.leaf 20608988400) .empty) (.leaf 21117610800)) (.node 21257636400 (.leaf 21242321100) (.leaf 21339318000))) (.node 21969797850 (.node 21704482800 (.leaf 21649708080) (.leaf 21782732400)) (.node 22348085760 (.leaf 22326922800) (.leaf 22473435600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23667243600 (.node 23173441200 (.node 22780414800 (.node 22697274600 (.leaf 22580878320) .empty) (.leaf 22946695200)) (.node 23512048560 (.leaf 23445536400) (.leaf 23570246700))) (.node 24297723450 (.node 24032408400 (.leaf 23726934000) (.leaf 24110658000)) (.node 24637212600 (.leaf 24443218800) (.leaf 24654848400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22503280800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20452489200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25773462000 (.node 24960535600 (.node 24831206400 (.node 24801361200 (.leaf 24792407640) .empty) (.leaf 24908803920)) (.node 25108340400 (.leaf 25025200200) (.leaf 25501366800))) (.node 26054859600 (.node 25898172300 (.leaf 25839974160) (.leaf 25995169200)) (.node 26360334000 (.leaf 26158532400) (.leaf 26438583600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27805778000 (.node 27236729520 (.node 27129286800 (.node 27003936960 (.leaf 26965138200) .empty) (.leaf 27159132000)) (.node 27353125800 (.leaf 27288461200) (.leaf 27436266000))) (.node 28226097900 (.node 28101387600 (.leaf 27829292400) (.leaf 28167899760)) (.node 28382785200 (.leaf 28323094800) (.leaf 28486458000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26771144400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29616386800 (.node 29293063800 (.node 28766509200 (.node 28688259600 (.leaf 28675810800) .empty) (.leaf 29099070000)) (.node 29487057600 (.leaf 29331862560) (.leaf 29564655120))) (.node 30133703600 (.node 29764191600 (.leaf 29681051400) (.leaf 29783754000)) (.node 30429313200 (.leaf 30157218000) (.leaf 30495825360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31814983200 (.node 31094434800 (.node 30928154400 (.node 30710710800 (.leaf 30651020400) .empty) (.leaf 31003736400)) (.node 31620989400 (.leaf 31426995600) (.leaf 31659788160))) (.node 32111679600 (.node 31964209200 (.leaf 31944312400) (.leaf 32092117200)) (.node 32461629200 (.leaf 32154472350) (.leaf 32485143600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30554023500 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28600228800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24676011360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16189664400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33948915000 (.node 33256080000 (.node 32978946000 (.node 32881949100 (.leaf 32823750960) .empty) (.leaf 33038636400)) (.node 33387354000 (.leaf 33331662000) (.leaf 33754921200))) (.node 34420042800 (.node 34272238000 (.node 34142908800 (.leaf 33987713760) .empty) (.leaf 34292134800)) (.node 34482397950 (.leaf 34439605200) (.leaf 34813069200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36082846800 (.node 35436200800 (.node 35306871600 (.node 35209874700 (.leaf 35151676560) .empty) (.leaf 35366562000)) (.node 35659587600 (.leaf 35584005600) (.leaf 35715279600))) (.node 36600163600 (.node 36315639360 (.leaf 36276840600) (.leaf 36470834400)) (.node 36747968400 (.leaf 36620060400) (.leaf 36767530800))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34996481520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37911931200 (.node 37634797200 (.node 37479602160 (.node 37324407120 (.leaf 37140994800) .empty) (.leaf 37537800300)) (.node 37764126400 (.leaf 37694487600) (.leaf 37863025200))) (.node 38604766200 (.node 38410772400 (.leaf 37987513200) (.leaf 38527168680)) (.node 38798760000 (.leaf 38643564960) (.leaf 38928089200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 40190950800 (.node 39865725900 (.node 39652332720 (.node 39138249150 (.leaf 39075894000) .empty) (.leaf 39807527760)) (.node 40073576400 (.leaf 39962722800) (.leaf 40092052000))) (.node 40616175600 (.node 40239856800 (.leaf 40221381200) (.leaf 40315438800)) (.node 40932691800 (.leaf 40738698000) (.leaf 40971490560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38947986000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36810323550 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 42290648400 (.node 41669868240 (.node 41403819600 (.node 41275911600 (.leaf 41256014800) .empty) (.leaf 41466174750)) (.node 42135453360 (.leaf 41980258320) (.leaf 42193651500))) (.node 42567782400 (.node 42529410000 (.node 42518876400 (.leaf 42401502000) .empty) (.leaf 42549306800)) (.node 42944101200 (.leaf 42643364400) (.leaf 43066623600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 44463378960 (.node 43731745200 (.node 43583940400 (.node 43489882800 (.leaf 43299416160) .empty) (.leaf 43603837200)) (.node 44152988880 (.leaf 43997793840) (.leaf 44308183920))) (.node 44877232400 (.node 44846802000 (.leaf 44729427600) (.leaf 44857335600)) (.node 45394549200 (.leaf 44971290000) (.leaf 90955378800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 43260617400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 91773990000 (.node 91254683520 (.node 91177086000 (.node 91106542800 (.leaf 91021890960) .empty) (.leaf 91217926800)) (.node 91620500400 (.leaf 91371079800) (.leaf 91694402800))) (.node 92263451280 (.node 92119341600 (.leaf 91953061200) (.leaf 92244051900)) (.node 92587950000 (.leaf 92418646320) (.leaf 92971528650))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 93545852400 (.node 93349816560 (.node 93311017800 (.node 93283304400 (.leaf 93117024000) .empty) (.leaf 93322429200)) (.node 93466212840 (.leaf 93434468400) (.leaf 93505011600))) (.node 94101915600 (.node 93699005400 (.leaf 93582609120) (.leaf 94022328400)) (.node 94417923600 (.leaf 94280986800) (.leaf 94447267200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 92987694800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 90994503600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41161957200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 95677742160 (.node 95355414000 (.node 94915875600 (.node 94746571920 (.leaf 94591376880) .empty) (.leaf 95315620400)) (.node 95611230000 (.leaf 95444949600) (.leaf 95638943400))) (.node 96350254000 (.node 95910534720 (.node 95832937200 (.leaf 95762394000) .empty) (.leaf 96026931000)) (.node 96479583200 (.leaf 96429841200) (.leaf 96608912400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 97772875200 (.node 97243801200 (.node 96919302480 (.node 96899903100 (.leaf 96775192800) .empty) (.leaf 97074497520)) (.node 97643546000 (.leaf 97274034000) (.leaf 97683339600))) (.node 98090319600 (.node 97966869000 (.leaf 97939155600) (.leaf 98005667760)) (.node 98238460320 (.leaf 98160862800) (.leaf 98354856600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 96745849200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 99402423120 (.node 99092033040 (.node 98936838000 (.node 98807508800 (.leaf 98757766800) .empty) (.leaf 99073774800)) (.node 99227828700 (.leaf 99103118400) (.leaf 99247228080))) (.node 100011265200 (.node 99601959600 (.leaf 99571726800) (.leaf 99971471600)) (.node 100267081200 (.leaf 100100800800) (.leaf 100294794600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 101419958640 (.node 101085692400 (.node 100774674000 (.node 100488788400 (.leaf 100418245200) .empty) (.leaf 100828277550)) (.node 101264763600 (.leaf 101135434400) (.leaf 101401700400))) (.node 101730348720 (.node 101555754300 (.leaf 101431044000) (.leaf 101575153680)) (.node 102299397200 (.leaf 101929885200) (.leaf 102339190800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 100333593360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 98446748400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 103747884240 (.node 102746170800 (.node 102622720200 (.node 102595006800 (.leaf 102497194800) .empty) (.leaf 102661518960)) (.node 103156203150 (.leaf 102816714000) (.leaf 103592689200))) (.node 104257810800 (.node 104058274320 (.leaf 103883679900) (.leaf 104110006000)) (.node 104667116400 (.leaf 104627322800) (.leaf 104756652000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 106075809840 (.node 105144639600 (.node 104989444560 (.node 104950645800 (.leaf 104922932400) .empty) (.leaf 105074096400)) (.node 105675570000 (.leaf 105484128750) (.leaf 105920614800))) (.node 106955248400 (.node 106437931600 (.leaf 106211605500) (.leaf 106585736400)) (.node 107084577600 (.leaf 106995042000) (.leaf 107153046000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 104825120400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 108403735440 (.node 107472565200 (.node 107317370160 (.node 107278571400 (.leaf 107250858000) .empty) (.leaf 107402022000)) (.node 108003495600 (.leaf 107812054350) (.leaf 108248540400))) (.node 109283174000 (.node 108765857200 (.leaf 108539531100) (.leaf 108913662000)) (.node 109412503200 (.leaf 109322967600) (.leaf 109480971600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 111611099600 (.node 110576466000 (.node 109729947600 (.node 109645295760 (.leaf 109606497000) .empty) (.leaf 110139979950)) (.node 110867456700 (.leaf 110731661040) (.leaf 111241587600))) (.node 111973221360 (.node 111740428800 (.leaf 111650893200) (.leaf 111934422600)) (.node 112904391600 (.leaf 112057873200) (.leaf 114068354400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 109578783600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 107200973880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 102428726400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 94571977500 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32757238800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 5 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 11639628000, 11639628000, 16295479200, 18623404800, 20951330400, 20951330400, 48886437600, 48886437600, 60526065600, 65181916800, 72165693600, 72165693600, 86133247200, 86133247200, 90789098400, 100100800800, 102428726400, 111740428800, 130363833600, 130363833600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 5 36082846800 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 5 20 phases = true := by
  decide +kernel

theorem exactSample_59_5 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 5 (by decide) 27935107200 36082846800 phases ?_ phasesBound witnessGap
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
