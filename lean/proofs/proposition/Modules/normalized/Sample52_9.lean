import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 232792560 (.node 116396280 (.node 33256080 (.leaf 21162960) .empty) (.leaf 155195040)) (.node 543182640 (.leaf 465585120) (.leaf 600359760))) (.node 1064194560 (.node 931170240 (.leaf 853572720) (.leaf 982901920)) (.node 1330243200 (.leaf 1163962800) (.leaf 1422621200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2627230320 (.node 1862340480 (.node 1629547920 (.leaf 1596291840) (.leaf 1656935280)) (.node 2327925600 (.leaf 2302059760) (.leaf 2560718160))) (.node 2793510720 (.node 2645370000 (.leaf 2638315680) (.leaf 2677114440)) (.node 3159327600 (.leaf 2916753840) (.leaf 3181498320))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1587222000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4345461120 (.node 4112668560 (.node 3691424880 (.node 3491888400 (.leaf 3414290880) .empty) (.leaf 3854010160)) (.node 4223522160 (.leaf 4211429040) (.leaf 4306662360))) (.node 5121436320 (.node 4733448720 (.leaf 4423058640) (.leaf 4790625840)) (.node 5254460640 (.leaf 5173168000) (.leaf 5269577040))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6492325840 (.node 5786557920 (.node 5612887280 (.leaf 5520509280) (.leaf 5777488080)) (.node 5847201360 (.leaf 5819814000) (.leaf 6052606560))) (.node 6835636080 (.node 6750984240 (.leaf 6518191680) (.leaf 6828581760)) (.node 6971524560 (.leaf 6867380520) (.leaf 6983776800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3259095840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8401695120 (.node 7708020320 (.node 7604556960 (.node 7371764400 (.leaf 7349593680) .empty) (.leaf 7682154480)) (.node 8044276240 (.leaf 7881690960) (.leaf 8302934640))) (.node 8777648880 (.node 8535727200 (.leaf 8413788240) (.leaf 8613324720)) (.node 9311702400 (.leaf 8923714800) (.leaf 9363434080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10010080080 (.node 9777287520 (.node 9544494960 (.leaf 9466897440) (.leaf 9710775360)) (.node 9967754160 (.leaf 9803153360) (.leaf 9976824000))) (.node 10708457760 (.node 10242872640 (.leaf 10037467440) (.leaf 10682591920)) (.node 11018847840 (.leaf 10941250320) (.leaf 11025902160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9459843120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12182810640 (.node 11872420560 (.node 11539859760 (.node 11174042880 (.leaf 11161790640) .empty) (.leaf 11562030480)) (.node 11950018080 (.leaf 11898286400) (.leaf 12071957040))) (.node 12604054320 (.node 12570798240 (.leaf 12493200720) (.leaf 12591961200)) (.node 12803590800 (.leaf 12725993280) (.leaf 12967914960))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13993419440 (.node 13657163520 (.node 13501968480 (.leaf 13342689360) (.leaf 13650109200)) (.node 13901041440 (.leaf 13734761040) (.leaf 13967553600))) (.node 14699187360 (.node 14227733520 (.leaf 14167090080) (.leaf 14433138720)) (.node 14898723840 (.leaf 14872858000) (.leaf 15131516400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13113980880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11057646600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7107019920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16140284160 (.node 15752296560 (.node 15364308960 (.node 15247912680 (.leaf 15216168240) .empty) (.leaf 15730125840)) (.node 16062686640 (.leaf 15898362480) (.leaf 16088552480))) (.node 16683466800 (.node 16274316240 (.leaf 16262223120) (.leaf 16373076720)) (.node 16794320400 (.leaf 16782227280) (.leaf 16916259360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17847429600 (.node 17532955440 (.node 17304246960 (.leaf 17158181040) (.leaf 17326417680)) (.node 17808630840 (.leaf 17692234560) (.leaf 17840375280))) (.node 18357356160 (.node 18157819680 (.leaf 17925027120) (.leaf 18183685520)) (.node 37260503280 (.leaf 18623404800) (.leaf 37583065520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16993856880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 38798760000 (.node 38283794640 (.node 38177979840 (.node 38022784800 (.leaf 37945187280) .empty) (.leaf 38277748080)) (.node 38643564960 (.leaf 38520321840) (.leaf 38791705680))) (.node 39109150080 (.node 38827348560 (.leaf 38809845360) (.leaf 38876357520)) (.node 39574735200 (.leaf 39341942640) (.leaf 39807527760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 40638929760 (.node 40273112880 (.node 40014454480 (.leaf 39849853680) (.leaf 40106832480)) (.node 40505905440 (.leaf 40372881120) (.leaf 40583502960))) (.node 41281880640 (.node 40893893040 (.leaf 40738698000) (.leaf 41204283120)) (.node 41333612320 (.leaf 41320679400) (.leaf 41415912720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 39840783840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 37745650800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 42652770160 (.node 42213050880 (.node 41935916880 (.node 41773331600 (.leaf 41450769360) .empty) (.leaf 42135453360)) (.node 42468014160 (.leaf 42368245920) (.leaf 42474060720))) (.node 42989026080 (.node 42833831040 (.leaf 42710587920) (.leaf 42981971760)) (.node 43017614640 (.leaf 43000111440) (.leaf 43066623600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 44463378960 (.node 44040119760 (.node 43765001280 (.leaf 43532208720) (.leaf 43997793840)) (.node 44297098560 (.leaf 44204720560) (.leaf 44381216880))) (.node 44829195840 (.node 44696171520 (.leaf 44563147200) (.leaf 44773769040)) (.node 45084159120 (.leaf 44928964080) (.leaf 45198513360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 43299416160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 45963597680 (.node 45606178800 (.node 45510945480 (.leaf 45472146720) (.leaf 45523878400)) (.node 45641035440 (.leaf 45627341760) (.leaf 45860134320))) (.node 46403316960 (.node 46126182960 (.leaf 46092926880) (.leaf 46325719440)) (.node 46658280240 (.leaf 46558512000) (.leaf 46664326800))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 48058730720 (.node 47256889680 (.node 47179292160 (.leaf 47024097120) (.leaf 47190377520)) (.node 47722474800 (.leaf 47489682240) (.leaf 47955267360))) (.node 48394986640 (.node 48188059920 (.leaf 48071663640) (.leaf 48230385840)) (.node 48571482960 (.leaf 48487364640) (.leaf 48653645040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 46843036240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 45394549200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 41437075680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15209113920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 49584815280 (.node 49274425200 (.node 49019461920 (.node 48964035120 (.leaf 48886437600) .empty) (.leaf 49119230160)) (.node 49288533840 (.leaf 49285510560) (.leaf 49388779440))) (.node 49817607840 (.node 49714144480 (.leaf 49701211560) (.leaf 49796444880)) (.node 50050400400 (.leaf 49831301520) (.leaf 50153863760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 51214363200 (.node 50748778080 (.node 50515985520 (.leaf 50316449040) (.leaf 50593583040)) (.node 50854592880 (.leaf 50848546320) (.leaf 51033302320))) (.node 51501930480 (.node 51380643600 (.leaf 51369558240) (.leaf 51447155760)) (.node 51679948320 (.leaf 51569678160) (.leaf 51912740880))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 50283192960 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 52943679360 (.node 52420651920 (.node 52300728480 (.node 52261929720 (.leaf 52248996800) .empty) (.leaf 52378326000)) (.node 52761749040 (.leaf 52533521040) (.leaf 52843911120))) (.node 53309496240 (.node 53154301200 (.leaf 53076703680) (.leaf 53209728000)) (.node 53475776640 (.leaf 53464691280) (.leaf 53478799920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 54783849120 (.node 54344129840 (.node 54007873920 (.leaf 53986710960) (.leaf 54240666480)) (.node 54506715120 (.leaf 54473459040) (.leaf 54706251600))) (.node 55171836720 (.node 55038812400 (.leaf 54939044160) (.leaf 55044858960)) (.node 55404629280 (.leaf 55223568400) (.leaf 55559824320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 53775081360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 52145533440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 56568592080 (.node 56335799520 (.node 55759944240 (.node 55692196560 (.leaf 55637421840) .empty) (.leaf 56103006960)) (.node 56452195800 (.leaf 56439262880) (.leaf 56490994560))) (.node 57034177200 (.node 56723787120 (.leaf 56610918000) (.leaf 56952015120)) (.node 57266969760 (.leaf 57133945440) (.leaf 57344567280))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 58198140000 (.node 57669066000 (.node 57654957360 (.leaf 57499762320) (.leaf 57666042720)) (.node 57940842960 (.leaf 57932091360) (.leaf 57965347440))) (.node 58663725120 (.node 58534395920 (.leaf 58430932560) (.leaf 58622644080)) (.node 58974115200 (.leaf 58896517680) (.leaf 59129310240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 57399994080 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 59882462640 (.node 59594895360 (.node 59362102800 (.leaf 59235125040) (.leaf 59413834480)) (.node 59761175760 (.leaf 59750090400) (.leaf 59827687920))) (.node 60681260640 (.node 60603663120 (.leaf 60293273040) (.leaf 60642461880)) (.node 60914053200 (.leaf 60801184080) (.leaf 60991650720))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 62122357440 (.node 61690028400 (.node 61508967520 (.leaf 61457235840) (.leaf 61590260160)) (.node 61856308800 (.leaf 61845223440) (.leaf 61859332080))) (.node 62621198640 (.node 62155613520 (.leaf 62131109040) (.leaf 62388406080)) (.node 62812910160 (.leaf 62724662000) (.leaf 62853991200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61224443280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59229078480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 55570909680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 63951441840 (.node 63552368880 (.node 63419344560 (.node 63319576320 (.leaf 63203180040) .empty) (.leaf 63425391120)) (.node 63785161440 (.leaf 63604100560) (.leaf 63940356480))) (.node 64483539120 (.node 64072728720 (.leaf 64017954000) (.leaf 64312007760)) (.node 64832727960 (.leaf 64793929200) (.leaf 64871526720))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 66035489520 (.node 65699233600 (.node 65414709360 (.leaf 65104319280) (.leaf 65647501920)) (.node 65780526240 (.leaf 65743357680) (.leaf 65880294480))) (.node 66578672160 (.node 66049598160 (.leaf 66046574880) (.leaf 66312623520)) (.node 66914928080 (.leaf 66811464720) (.leaf 67003176240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 64991450160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 68141707920 (.node 67615657200 (.node 67509842400 (.node 67393446120 (.leaf 67354647360) .empty) (.leaf 67609610640)) (.node 67794366640 (.leaf 67742634960) (.leaf 68130622560))) (.node 68673805200 (.node 68234085920 (.leaf 68208220080) (.leaf 68502273840)) (.node 69061792800 (.leaf 68984195280) (.leaf 69139390320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70225755600 (.node 69837768000 (.node 69553243760 (.leaf 69294585360) (.leaf 69604975440)) (.node 69933623760 (.leaf 69889499680) (.leaf 69992963040))) (.node 70502889600 (.node 70239864240 (.leaf 70236840960) (.leaf 70303353120)) (.node 70768938240 (.leaf 70683172560) (.leaf 71001730800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 69205902480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 67044257280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 71932901040 (.node 71583712200 (.node 71298012240 (.node 71234523360 (.leaf 71193442320) .empty) (.leaf 71544913440)) (.node 71799876720 (.leaf 71700108480) (.leaf 71805923280))) (.node 72424352000 (.node 72331974000 (.leaf 71984632720) (.leaf 72398486160)) (.node 72864071280 (.leaf 72476083680) (.leaf 73096863840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 74123889840 (.node 73484851440 (.node 73329656400 (.leaf 73252058880) (.leaf 73396168560)) (.node 73795241520 (.leaf 73743509840) (.leaf 74028034080))) (.node 74430130320 (.node 74416021680 (.leaf 74183229120) (.leaf 74427107040)) (.node 74693155680 (.leaf 74493619200) (.leaf 74873438640))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 73174461360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 75890374560 (.node 75424789440 (.node 75225252960 (.leaf 75191996880) (.leaf 75295460240)) (.node 75735179520 (.leaf 75488278320) (.leaf 75773978280))) (.node 76522240080 (.node 76123167120 (.leaf 75996189360) (.leaf 76174898800)) (.node 76614618080 (.leaf 76588752240) (.leaf 76666349760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78218300160 (.node 77519922480 (.node 77364727440 (.leaf 77054337360) (.leaf 77442324960)) (.node 77933775920 (.leaf 77586434640) (.leaf 77985507600))) (.node 78620396400 (.node 78334696440 (.leaf 78314155920) (.leaf 78373495200)) (.node 78883421760 (.leaf 78683885280) (.leaf 79149470400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 76743947280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74959204320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 71105194160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 63164381280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 48753413280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 52 9 23589646080) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 55559824320 =
      [0, 0, 1551950400, 3802278480, 13113980880, 15829894080, 22037695680, 23667243600, 26693546880, 26771144400, 27314327040, 32978946000, 56568592080, 56568592080, 63397173840, 75424789440, 82253371200, 103747884240, 107394967680, 108636528000, 113680366800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 9 55559824320 = 23589646080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 52 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 52 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 52 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 52 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 52 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 52 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 52 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 52 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 52 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 52 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 52 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 52 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 52 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 52 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 52 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 52 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 52 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 52 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 52 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 52 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 52 9 20 phases = true := by
  decide +kernel

theorem exactSample_52_9 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((23589646080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 52 9 (by decide) 23589646080 55559824320 phases ?_ phasesBound witnessGap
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
